import Langlands.Endoscopy.Weighted.JordanNeutral
import Langlands.Endoscopy.Weighted.DiagramDescent
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Rational.RadicalGaloisInnerTransport
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.SchemeActionRationalPoints

/-! # The rational inner action of the torsion coordinate -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField

namespace DiagramJordan

section Field
variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [IsGalois F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "𝔸" => CommAlgCat.of F K
local notation "G₁" => baseChanged F K G

private theorem inner_eq (red : IsConnectedReductive G) (x y : rationalPoints G)
    (h : ∀ z, MulAut.conj x z = MulAut.conj y z) [IsAlgClosed F] :
    (G.innerIso x).hom = (G.innerIso y).hom := by
  have : IsAffineHom G.X.hom := red.isAffineHom
  have : Smooth G.X.hom := red.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ G.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro z
  change rationalPoints.map (G.innerIso x).hom z = rationalPoints.map (G.innerIso y).hom z
  rw [rationalPoints_map_innerIso, rationalPoints_map_innerIso]
  exact h z

omit [IsGalois F K] in
private theorem invariant (red : IsConnectedReductive G) (x : rationalPoints G₁)
    (hx : ∀ σ : K ≃ₐ[F] K, ∃ z ∈ Subgroup.center (G.affinePoints 𝔸),
      σ • baseChangeCoeffEquiv F K G x = z * baseChangeCoeffEquiv F K G x) (σ : K ≃ₐ[F] K) :
    ((G₁).innerIso (GaloisPointComparison.rationalConjugate F K G σ x)).hom = ((G₁).innerIso x).hom := by
  apply inner_eq (red.baseChange_fieldPoint _)
  intro z
  obtain ⟨c, hc, he⟩ := hx σ
  apply (baseChangeCoeffEquiv F K G).injective
  rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv,
    baseChangeCoeffEquiv_rationalConjugate]
  change σ • baseChangeCoeffEquiv F K G x * _ * (σ • baseChangeCoeffEquiv F K G x)⁻¹ = _
  rw [he, mul_inv_rev, map_mul, map_mul, map_inv, mul_assoc c, ← mul_assoc, mul_assoc c,
    ← Subgroup.mem_center_iff.mp hc, mul_inv_cancel_right]

/-- Conjugation by a geometric point with central Galois discrepancies,
as an automorphism of the group over the ground field. -/
structure InnerAction (G : GroupScheme (Spec (CommRingCat.of F))) (eps : G.affinePoints 𝔸) where
  α : Aut G
  action : G.affinePointsTarget α.asIso.hom 𝔸 = (MulAut.conj eps).toMonoidHom

theorem innerAction (red : IsConnectedReductive G) (eps : G.affinePoints 𝔸)
    (h : ∀ σ : K ≃ₐ[F] K, ∃ z ∈ Subgroup.center (G.affinePoints 𝔸), σ • eps = z * eps) :
    Nonempty (InnerAction G eps) := by
  have : IsAffineHom G.X.hom := red.isAffineHom
  let E := baseChangeCoeffEquiv F K G
  let x := E.symm eps
  let e := (G₁).innerIso x
  have hx : E x = eps := E.apply_symm_apply _
  have hf (σ : K ≃ₐ[F] K) :
      (GroupScheme.baseChange (galoisBaseMap F K σ)).map e.hom ≫
          (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
            (galoisBaseMap_over F K σ) G).hom =
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) G).hom ≫ e.hom := by
    have he := invariant red x (by rw [show baseChangeCoeffEquiv F K G x = eps from hx]; exact h) σ
    have hv := radicalGaloisHom_comp_innerIso (G := G) (𝟙 _) x σ
    rw [he] at hv
    unfold radicalGaloisHom at hv
    rw [(GroupScheme.baseChange (galoisBaseMap F K σ)).map_id, Category.id_comp, Category.id_comp] at hv
    exact hv
  let a := Descent.GaloisHom.iso e.hom hf
  refine ⟨Aut.of a, ?_⟩
  apply MonoidHom.ext
  intro z
  obtain ⟨t, rfl⟩ := E.surjective z
  change G.affinePointsTarget a.hom 𝔸 (baseChangeCoeffEquiv F K G t) = MulAut.conj eps (E t)
  rw [← baseChangeCoeffEquiv_map]
  have ha : (GroupScheme.baseChange (baseMap F K)).map a.hom = e.hom :=
    Descent.GaloisHom.baseChange_iso_hom e.hom hf
  rw [ha]
  change E (rationalPoints.map ((G₁).innerIso x).hom t) = _
  rw [rationalPoints_map_innerIso]
  change E (x * t * x⁻¹) = eps * E t * eps⁻¹
  rw [map_mul, map_mul, map_inv, hx]

end Field

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Z : DiagramCentralCocycle D}

/-- Existence of the neutral centralizer required for descent. -/
theorem exists_centralizer (Q : DiagramJordan D gamma) (hr : Z.RationalH gamma)
    (hB : letI : IsAffineHom D.H.X.hom := D.redH.isAffineHom
          WaldspurgerGroupBound F D.H) : Nonempty Q.Centralizer := by
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  obtain ⟨A⟩ := innerAction D.redH Q.ε (fun σ => ⟨_, Z.centerH σ, Q.rational_part hr σ⟩)
  obtain ⟨m, hm, hp, he⟩ := Q.torsion
  obtain ⟨H, j, hj⟩ := (primeToFixed F D.H D.redH hB A.α m hm hp
    (aut_pow D.redH A.α Q.ε A.action m he)).1
  exact ⟨A.α, A.action, H, j, hj⟩

end DiagramJordan
end Langlands.Endoscopy.Weighted.Unramified
