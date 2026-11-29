import Langlands.Geometry.Building.TorusFiltration.GaloisStatements
import Langlands.Geometry.Building.TorusFiltration.StructuralProof
import Langlands.GroupScheme.IntegralModel.CongruenceConjugation
import Langlands.Geometry.Building.UnramifiedConjugateZeroDatum
import Langlands.GroupScheme.Rational.ConjugateSection

/-! # Galois stability at depth zero and under the congruence step -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj NNReal ValuativeRel

namespace Langlands.Geometry.Building

section Local

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  [IsAffine (torusUnramifiedBaseChange F T).X.left] (hT : IsTorus T.toGrp)

local notation "K" => inertiaFixedField F
local notation "Tₖ" => torusUnramifiedBaseChange F T

/-- The conjugate of the unramified base change, identified with the
unramified base change itself. -/
def torusGaloisDescentIso (σ : K ≃ₐ[F] K) :
    (CommGroupScheme.baseChange (galoisBaseMap F K σ)).obj Tₖ ≅ Tₖ :=
  CommGroupScheme.isoOfGroupIso
    (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) T.toGrp)

omit [IsAffine (torusUnramifiedBaseChange F T).X.left] in
/-- The identification is compatible with the projections to the generic group. -/
theorem torusGaloisDescentIso_hom_fst (σ : K ≃ₐ[F] K) :
    (CommGroupScheme.groupHom (torusGaloisDescentIso F T σ).hom).hom.hom.left ≫
        CategoryTheory.Limits.pullback.fst T.X.hom (baseMap F K) =
      CategoryTheory.Limits.pullback.fst (Tₖ).X.hom (galoisBaseMap F K σ) ≫
        CategoryTheory.Limits.pullback.fst T.X.hom (baseMap F K) :=
  descentBaseChangeIso_hom_fst (baseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) T.toGrp

omit [IsAffine (torusUnramifiedBaseChange F T).X.left] in
/-- Changing sections along `Spec σ` and then identifying the conjugate torus
with the original one is coefficient conjugation of points. -/
theorem torusGaloisDescentIso_map_baseChangeSection (σ : K ≃ₐ[F] K)
    (x : rationalPoints (Tₖ).toGrp) :
    rationalPoints.map (CommGroupScheme.groupHom (torusGaloisDescentIso F T σ).hom)
        (baseChangeSectionHom (galoisBaseMap F K σ) (Tₖ).toGrp x) =
      rationalConjugate F K T.toGrp σ x := by
  symm
  apply rationalConjugate_eq_of_fst F K T.toGrp σ
  simp only [rationalPoints.map_apply, Over.comp_left]
  rw [Category.assoc, torusGaloisDescentIso_hom_fst, ← Category.assoc,
    baseChangeSectionHom_fst, Category.assoc]

omit [IsAffine (torusUnramifiedBaseChange F T).X.left] in
/-- The image under the identification of a subgroup containing the changed
section contains the conjugate point. -/
theorem rationalConjugate_mem_map_torusGaloisDescentIso (σ : K ≃ₐ[F] K)
    (x : rationalPoints (Tₖ).toGrp)
    (H : Subgroup (rationalPoints ((CommGroupScheme.baseChange (galoisBaseMap F K σ)).obj Tₖ).toGrp))
    (h : baseChangeSectionHom (galoisBaseMap F K σ) (Tₖ).toGrp x ∈ H) :
    rationalConjugate F K T.toGrp σ x ∈
      H.map (rationalPoints.map (CommGroupScheme.groupHom (torusGaloisDescentIso F T σ).hom)) := by
  refine Subgroup.mem_map.mpr ⟨_, h, ?_⟩
  symm
  apply rationalConjugate_eq_of_fst F K T.toGrp σ
  erw [rationalPoints.map_apply]
  rw [Over.comp_left, Category.assoc, torusGaloisDescentIso_hom_fst, ← Category.assoc,
    baseChangeSectionHom_fst, Category.assoc]

instance conjugateTorus_isAffine {U : CommGroupScheme (Spec (CommRingCat.of K))}
    [IsAffine U.X.left] {σ : K ≃ₐ[F] K} :
    IsAffine ((CommGroupScheme.baseChange (galoisBaseMap F K σ)).obj U).X.left := by
  change IsAffine (CategoryTheory.Limits.pullback U.X.hom _)
  infer_instance

/-- Changing sections along `Spec σ` sends the Iwahori subgroup into the
Iwahori subgroup of the conjugate torus for the conjugate splitting field. -/
theorem baseChangeSection_mem_conjugate_torusNormIwahori
    (U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine U.X.left] (σ : K ≃ₐ[F] K)
    (S : LocalTorusSplittingData F U) {x : rationalPoints U.toGrp}
    (hx : x ∈ torusNormIwahori K S.L (intermediateValuation F S.L) U) :
    baseChangeSectionHom (galoisBaseMap F K σ) U.toGrp x ∈
      torusNormIwahori K (unramifiedConjugateField F σ S.L)
        (intermediateValuation F (unramifiedConjugateField F σ S.L))
        ((CommGroupScheme.baseChange (galoisBaseMap F K σ)).obj U) :=
  map_torusNormIwahori_le_fieldIso_square σ.toRingEquiv
    (unramifiedConjugateFieldEquiv F σ S.L) (unramifiedConjugateFieldEquiv_commutes F σ S.L)
    (intermediateValuation F S.L) (intermediateValuation F (unramifiedConjugateField F σ S.L))
    (unramifiedConjugateFieldEquiv_valuation_isEquiv F σ S.L) U
    (Subgroup.mem_map_of_mem _ hx)

/-- The conjugate splitting field splits the conjugate torus. -/
theorem conjugateTorus_isSplitTorus
    (U : CommGroupScheme (Spec (CommRingCat.of K))) (σ : K ≃ₐ[F] K)
    (S : LocalTorusSplittingData F U) :
    IsSplitTorus (baseChanged K (unramifiedConjugateField F σ S.L)
      ((CommGroupScheme.baseChange (galoisBaseMap F K σ)).obj U).toGrp) :=
  isSplitTorus_fieldIso_square σ.toRingEquiv
    (unramifiedConjugateFieldEquiv F σ S.L) (unramifiedConjugateFieldEquiv_commutes F σ S.L)
    U S.splits

/-- Depth zero: the Iwahori subgroup of the unramified base change is stable
under the coefficient Galois group. -/
theorem minimalCongruentGaloisStable_zero : MinimalCongruentGaloisStable F T hT 0 := by
  intro σ x hx
  let S := localTorusSplittingData F Tₖ (IsTorus.baseChange hT)
  rw [minimalCongruentPoints_zero, connectedNeronModel_integralPoints,
    localTorusFiltration_zero F S.L Tₖ (IsTorus.baseChange hT) S.splits] at hx ⊢
  have h1 := baseChangeSection_mem_conjugate_torusNormIwahori F Tₖ σ S hx
  exact map_localTorusNormIwahori_le F (unramifiedConjugateField F σ S.L)
    ((CommGroupScheme.baseChange (galoisBaseMap F K σ)).obj Tₖ) S.L
    (conjugateTorus_isSplitTorus F Tₖ σ S) S.splits (torusGaloisDescentIso F T σ).hom
    (rationalConjugate_mem_map_torusGaloisDescentIso F T σ x _ h1)

/-- The congruence step: stability at depth `r` gives stability at depth `r + 1`.
The smooth model at depth `r` descends to the base field, and the next subgroup
is the first congruence subgroup of the descended model's base change. -/
theorem minimalCongruentGaloisStable_add_one {r : ℝ≥0}
    (h : MinimalCongruentGaloisStable F T hT r) :
    MinimalCongruentGaloisStable F T hT (r + 1) := by
  obtain ⟨N, hN, -, hPts⟩ := minimalCongruentConnectedModel F Tₖ (IsTorus.baseChange hT) r
  obtain ⟨M, hM, ⟨e⟩⟩ := IntegralModel.unramifiedSmoothModelDescent F T.toGrp N hN
    (fun σ g hg => hPts.ge (h σ g (hPts.le hg)))
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  have hMs : M.baseChangeUnramified.IsSmooth :=
    M.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hM
  have hcong := minimalCongruentCongruence F Tₖ (IsTorus.baseChange hT) r
    M.baseChangeUnramified hMs (e.integralPoints_eq.trans hPts)
  intro σ x hx
  rw [← hcong] at hx ⊢
  exact (M.rationalConjugate_mem_baseChangeUnramified_congruenceSubgroup_iff σ x).mpr hx

/-- Stability passes from a depth to all its translates by natural numbers. -/
theorem minimalCongruentGaloisStable_add_nat {r : ℝ≥0}
    (h : MinimalCongruentGaloisStable F T hT r) (n : ℕ) :
    MinimalCongruentGaloisStable F T hT (r + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := minimalCongruentGaloisStable_add_one F T hT ih
    rwa [Nat.cast_succ, ← add_assoc]

end Local

end Langlands.Geometry.Building
