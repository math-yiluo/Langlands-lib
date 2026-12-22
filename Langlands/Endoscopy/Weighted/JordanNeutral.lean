import Langlands.Endoscopy.Weighted.DiagramSupport
import Langlands.Endoscopy.Weighted.TransportedTwist
import Langlands.Endoscopy.Weighted.PrimeToFixedProof
import Langlands.GroupScheme.Rational.FixedTopology
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Descent of the unipotent factor to the neutral centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

local instance jordanGeometricTopology (G : GroupScheme (Spec (CommRingCat.of F))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) :=
  letI : TopologicalSpace 𝔸 := sepClosureTopology F
  G.affinePointsTopologicalSpace 𝔸

local instance rationalTopology (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

namespace DiagramJordan

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem natural (f : G ⟶ H) (x : rationalPoints G) :
    twistRationalMap F H (rationalPoints.map f x) =
      G.affinePointsTarget f 𝔸 (twistRationalMap F G x) := by
  change GaloisPoint.extend F Ω H (rationalCoeffEquiv F H (rationalPoints.map f x)) = _
  rw [rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality f (CommAlgCat.ofHom (Algebra.ofId F Ω))) _

private theorem embedding [IsAffine G.X.left] : IsEmbedding (twistRationalMap F G) := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := sepClosureNormedField F
  let := spectralNorm.normedAlgebra F Ω
  have h : IsInducing (algebraMap F Ω) := (algebraMap_isometry F Ω).isEmbedding.isInducing
  exact IsEmbedding.subtypeVal.comp (GaloisPoint.rationalFixedHomeomorph F Ω G h).isEmbedding

/-- Recover a rational point and its convergence in the rational point topology. -/
theorem lift_unipotent [IsAffine G.X.left] (u : G.affinePoints 𝔸)
    (hr : ∀ σ : Γ, σ • u = u) (ht : IsTopUnipotent (residueChar F) u) :
    ∃ x : rationalPoints G, IsTopUnipotent (residueChar F) x ∧ twistRationalMap F G x = u := by
  let E := (rationalCoeffEquiv F G).trans (GaloisPoint.algebraicFixedEquiv F Ω G)
  let x := E.symm ⟨u, hr⟩
  have hx : twistRationalMap F G x = u := congrArg Subtype.val (E.apply_symm_apply ⟨u, hr⟩)
  refine ⟨x, ?_, hx⟩
  apply (embedding (G := G)).isInducing.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, map_one, map_pow, hx, IsTopUnipotent] using ht

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A torsion identity for the conjugating point is a torsion identity
for the automorphism on the entire smooth affine group. -/
theorem aut_pow (red : IsConnectedReductive G) (α : Aut G) (e : G.affinePoints 𝔸)
    (ha : G.affinePointsTarget α.asIso.hom 𝔸 = (MulAut.conj e).toMonoidHom)
    (m : ℕ) (hm : e ^ m = 1) : α ^ m = 1 := by
  have hpow (n : ℕ) (z : G.affinePoints 𝔸) :
      G.affinePointsTarget (α ^ n).asIso.hom 𝔸 z = MulAut.conj (e ^ n) z := by
    induction n generalizing z with
    | zero =>
      rw [pow_zero, pow_zero, map_one, MulAut.one_apply, Aut.one_asIso, Iso.refl_hom,
        affinePointsTarget_apply]
      simp
    | succ n ih =>
      rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, pow_succ, map_mul, MulAut.mul_apply]
      change z ≫ (α.asIso.hom.hom.hom ≫ (α ^ n).asIso.hom.hom.hom) = _
      rw [← Category.assoc]
      change G.affinePointsTarget (α ^ n).asIso.hom 𝔸 (G.affinePointsTarget α.asIso.hom 𝔸 z) = _
      rw [ha]
      exact ih _
  have : IsAffineHom G.X.hom := red.isAffineHom
  have : Smooth G.X.hom := red.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ G.X.hom
  apply Aut.ext
  apply Iso.ext
  apply Grp.hom_ext
  apply SplitExistence.ext_of_extPoints Ω
  intro z
  change z ≫ _ = z ≫ 𝟙 G.X
  rw [Category.comp_id]
  have h := hpow m
  rw [hm, map_one] at h
  exact h z

variable {D : DiagramReference F} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

/-- The neutral centralizer of the prime-to-residue-characteristic factor,
with its action specified on geometric points. -/
structure Centralizer (Q : DiagramJordan D gamma) where
  α : Aut D.H
  action : D.H.affinePointsTarget α.asIso.hom 𝔸 = (MulAut.conj Q.ε).toMonoidHom
  group : GroupScheme (Spec (CommRingCat.of F))
  incl : group ⟶ D.H
  fixed : IsConnectedFixed α incl

variable {Q : DiagramJordan D gamma}

/-- The entire unipotent factor lifts to a rational topologically
unipotent point of the neutral centralizer. -/
theorem Centralizer.lift (C : Q.Centralizer)
    (hB : letI : IsAffineHom D.H.X.hom := D.redH.isAffineHom
          WaldspurgerGroupBound F D.H) :
    ∃ red : IsConnectedReductive C.group,
      letI : IsAffineHom C.group.X.hom := red.isAffineHom
      letI : IsAffine C.group.X.left := isAffine_of_isAffineHom C.group.X.hom
      ∃ v : rationalPoints C.group, IsTopUnipotent (residueChar F) v ∧
        C.group.affinePointsTarget C.incl 𝔸 (twistRationalMap F C.group v) = Q.unipotent := by
  obtain ⟨α, ha, H, j, hj⟩ := C
  dsimp only
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  obtain ⟨u, ht, hu⟩ := lift_unipotent Q.unipotent Q.rational Q.top
  have hf : rationalPoints.map α.asIso.hom u = u := by
    apply (embedding (G := D.H)).injective
    rw [natural, ha, hu]
    change MulAut.conj Q.ε Q.unipotent = _
    rw [MulAut.conj_apply, ← Q.commute.eq, mul_inv_cancel_right]
  obtain ⟨m, hm, hp, he⟩ := Q.torsion
  obtain ⟨_, red, _, _, _, hl⟩ := (primeToFixed F D.H D.redH hB α m hm hp
    (aut_pow D.redH α Q.ε ha m he)).2 H j hj
  obtain ⟨v, htv, hv⟩ := (hl u ht).mp hf
  exact ⟨red, v, htv, (natural j v).symm.trans ((congrArg _ hv).trans hu)⟩

/-- Membership needed for the adjoint correction. -/
theorem Centralizer.neutral (C : Q.Centralizer)
    (hB : letI : IsAffineHom D.H.X.hom := D.redH.isAffineHom
          WaldspurgerGroupBound F D.H) :
    Q.unipotent ∈ (C.group.affinePointsTarget C.incl 𝔸).range := by
  obtain ⟨_, v, _, hv⟩ := C.lift hB
  exact ⟨twistRationalMap F C.group v, hv⟩

end DiagramJordan
end Langlands.Endoscopy.Weighted.Unramified
