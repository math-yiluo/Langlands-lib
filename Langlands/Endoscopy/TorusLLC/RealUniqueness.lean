import Langlands.Endoscopy.TorusLLC.Uniqueness
import Langlands.GroupScheme.Torus.RealTorusNormRepresentatives
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.GaloisNormRational
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity

/-! # Real torus points from induced tori -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open _root_.Opposite
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

section Cocharacters

variable (F K : Type) [Field F] [Field K] [Algebra F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "j" => algebraBaseMap F K

/-- Evaluation after base change agrees with evaluation of the original cocharacter. -/
theorem cocharacter_baseChange_value (ν : cocharacterLattice T) (a : Kˣ) :
    WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom
      (cocharacterLattice.baseChange j T ν)) K a =
      (Gm.algebraPointsEquiv (R := CommRingCat.of F) K).symm a ≫
        (CommGroupScheme.groupHom ν).hom.hom := by
  let U := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))
  let V := (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))
  let x := (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm a
  let y := (Gm.algebraPointsEquiv (R := CommRingCat.of F) K).symm a
  let t := (Lie.affineBaseTestIso F K K).inv
  have hx : t ≫ (Gm.pointsEquiv _ ((Over.map j).obj U)).symm (Gm.pointsEquiv _ U x) = y := by
    apply (Gm.pointsEquiv (Spec (CommRingCat.of F)) V).injective
    rw [Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
    apply Units.ext
    apply (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
       (Units.map t.left.appTop.hom.toMonoidHom (Gm.pointsEquiv _ U x)).val = _
    have ht : t.left = 𝟙 (Spec (CommRingCat.of K)) := rfl
    rw [ht, Scheme.Hom.id_appTop]
    change (Gm.algebraPointsEquiv (R := CommRingCat.of K) K x : K) =
      (Gm.algebraPointsEquiv (R := CommRingCat.of F) K y : K)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  change t ≫ baseChangePointsEquiv j T.toGrp U
      (x ≫ (CommGroupScheme.groupHom (cocharacterLattice.baseChange j T ν)).hom.hom) =
    y ≫ (CommGroupScheme.groupHom ν).hom.hom
  rw [cocharacterLattice.baseChange_points, ← Category.assoc, hx]

/-- The rational point of a cocharacter at a base-field unit. -/
def rationalCocharacterValue (ν : cocharacterLattice T) : Fˣ →* rationalPoints T.toGrp :=
  (rationalPoints.map (CommGroupScheme.groupHom ν)).comp
    (((rationalCoeffEquiv F (Gm (Spec (CommRingCat.of F))).toGrp).symm.toMonoidHom).comp
      (Gm.algebraPointsEquiv (R := CommRingCat.of F) F).symm.toMonoidHom)

theorem extend_rationalCocharacterValue (ν : cocharacterLattice T) (a : Fˣ) :
    GaloisPoint.extend F K T.toGrp (rationalCoeffEquiv F T.toGrp (rationalCocharacterValue F T ν a)) =
      WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom
        (cocharacterLattice.baseChange j T ν)) K (Units.map (algebraMap F K).toMonoidHom a) := by
  rw [cocharacter_baseChange_value]
  simp only [rationalCocharacterValue, MonoidHom.comp_apply, rationalCoeffEquiv_map,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, affinePointsTarget_apply]
  change Lie.affineMap T.toGrp (Algebra.ofId F K) _ =
    (Gm.algebraPointsEquiv (R := CommRingCat.of F) K).symm
      (Units.map (Algebra.ofId F K).toRingHom.toMonoidHom a) ≫ _
  rw [Gm.algebraPointsEquiv_symm_naturality, Lie.affineMap_apply, Lie.affineMap_apply,
    Category.assoc]

end Cocharacters

theorem induced_of_split {F : Type} [Field F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsSplitTorus T.toGrp) : IsInducedTorus T := by
  let U := (CommGroupScheme.baseChange (algebraBaseMap F F)).obj T
  have hs : IsSplitTorus U.toGrp := hT.baseChange _
  obtain ⟨_, _⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite hs
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hs,
    _, Module.Free.chooseBasis ℤ (characterLattice U), ?_⟩
  intro σ i
  have hσ : σ = 1 := Subsingleton.elim _ _
  exact ⟨i, by rw [hσ, map_one]; rfl⟩

local notation "Ω" => AlgebraicClosure ℝ

private theorem real_degree : Module.finrank ℝ Ω = 2 :=
  FieldTheory.finrank_algebraicClosure_of_equiv_real (RingEquiv.refl ℝ)

local instance : FiniteDimensional ℝ Ω := FiniteDimensional.of_finrank_pos (by rw [real_degree]; decide)

section RealPoints

variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ))) (hT : IsTorus T.toGrp)

local notation "U" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap ℝ Ω)) T

include hT in
/-- Every real torus point is a product of a rational cocharacter at `-1` and a norm. -/
theorem real_point_decomposition [IsAffine T.X.left] (x : rationalPoints T.toGrp) :
    ∃ (ν : cocharacterLattice T) (y : rationalPoints (U).toGrp),
      x = rationalCocharacterValue ℝ T ν (-1) * rationalNorm ℝ Ω T y := by
  classical
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hcard : Nat.card (Ω ≃ₐ[ℝ] Ω) = 2 := (IsGalois.card_aut_eq_finrank ℝ Ω).trans real_degree
  obtain ⟨σ, hσ, hall⟩ := (Nat.card_eq_two_iff' (1 : Ω ≃ₐ[ℝ] Ω)).mp hcard
  obtain ⟨nuK, z, hνK, hx⟩ := realTorusNormRepresentatives ℝ (RingEquiv.refl ℝ) T hT
    (rationalCoeffEquiv ℝ T.toGrp x)
  obtain ⟨ν, hν⟩ := (galoisInvariantLattices ℝ Ω T).2.2 ⟨nuK, hνK⟩
  have he : cocharacterLattice.baseChange (algebraBaseMap ℝ Ω) T ν = nuK := congrArg Subtype.val hν
  have hΓ : (Finset.univ : Finset (Ω ≃ₐ[ℝ] Ω)) = {1, σ} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hg : g = 1
    · exact Or.inl hg
    · exact Or.inr ((hall g hg).trans (hall σ hσ).symm)
  refine ⟨ν, (baseChangeCoeffEquiv ℝ Ω T.toGrp).symm z, ?_⟩
  apply (rationalCoeffEquiv ℝ T.toGrp).injective
  apply GaloisPoint.extend_injective ℝ Ω T.toGrp
  have hneg : Units.map (algebraMap ℝ Ω).toMonoidHom (-1) = -1 := by
    apply Units.ext
    change algebraMap ℝ Ω (-1) = -1
    simp
  rw [map_mul, rationalCoeffEquiv_rationalNorm, MulEquiv.apply_symm_apply, map_mul,
    extend_rationalCocharacterValue, he, hneg, GaloisPoint.extend_norm, hΓ,
    Finset.prod_insert (Finset.notMem_singleton.mpr hσ.symm), Finset.prod_singleton,
    GaloisPoint.conjugate_one]
  exact hx σ hσ

end RealPoints

open Cover LocalDuality MW

/-- Over the real field the normalization determines the entire correspondence
for fixed Weil reciprocity. -/
theorem normalized_real_eq {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {ρ : W →ₜ* Gal(AlgebraicClosure ℝ/ℝ)} {r : Reciprocity ρ} {L M : Correspondence ρ}
    (hr : IsWeilReciprocity ρ r) (hL : IsNormalizedTorusLLC ρ r L)
    (hM : IsNormalizedTorusLLC ρ r M) : L = M := by
  funext T hT
  let A := toTorusLaw ρ L hL.1
  let B := toTorusLaw ρ M hM.1
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom T.X.hom
  let V := (CommGroupScheme.baseChange (algebraBaseMap ℝ Ω)).obj T
  have hV : IsTorus V.toGrp := hT.baseChange (K := Ω)
  let := hV.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := hV.isConnectedReductive_of_fieldSplitting.smooth
  let := isAffine_of_isAffineHom V.X.hom
  let : LocallyOfFiniteType (baseChanged ℝ Ω T.toGrp).X.hom :=
    inferInstanceAs (LocallyOfFiniteType V.X.hom)
  have heq (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) :
      A.assign T hT a = B.assign T hT a := by
    have hmap (P : CommGroupScheme (Spec (CommRingCat.of ℝ))) (hP : IsInducedTorus P)
        (f : P.toGrp ⟶ T.toGrp) (y : rationalPoints P.toGrp) :
        A.assign T hT a (rationalPoints.map f y) = B.assign T hT a (rationalPoints.map f y) := by
      rw [← A.natural P T hP.isTorus hT f a y, ← B.natural P T hP.isTorus hT f a y]
      exact DFunLike.congr_fun (normalized_induced_eq hr hL hM P hP _) _
    apply MonoidHom.ext
    intro x
    obtain ⟨ν, y, rfl⟩ := real_point_decomposition T hT x
    rw [map_mul, map_mul]
    congr 1
    · exact hmap (Gm _) (induced_of_split _ isSplitTorus_gm) (CommGroupScheme.groupHom ν) _
    · rw [← GaloisNorm.norm_rationalPoints ℝ Ω T y]
      exact hmap _ (AffineWeil.isInducedTorus_commGroupScheme ℝ Ω V (induced_of_algClosed V hV))
        (GaloisNorm.norm ℝ Ω T) _
  refine DFunLike.ext _ _ fun z => DFunLike.ext _ _ fun x => ?_
  rw [← toTorusLaw_assign_symm ρ L hL.1, ← toTorusLaw_assign_symm ρ M hM.1]
  exact DFunLike.congr_fun (heq _) _

end Langlands.Endoscopy.TorusLLC
