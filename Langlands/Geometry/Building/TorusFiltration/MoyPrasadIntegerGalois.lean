import Langlands.Geometry.Building.TorusFiltration.GaloisStatements
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadModelEvaluation
import Langlands.GroupScheme.IntegralModel.CongruenceLieCoefficientConjugation
import Langlands.GroupScheme.IntegralModel.CongruenceLiePrincipalEvaluation
import Langlands.Geometry.FormalGroup.CompletedUnramifiedFrobenius
import Langlands.Galois.Local.SeparableUnramifiedCompletion

/-! # Galois compatibility of the integer-shift torus comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal ValuativeRel Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Geometry.Building

open GaloisPointComparison
open UnramifiedCompletion (maximalIdeal_before_eq_span_uniformizer)

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "T" => torusUnramifiedBaseChange F S
local notation "hT" => IsTorus.baseChange hS

private local instance : Algebra ↥𝒪[F] O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] O K :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private theorem integerConjugation_commutes (σ : K ≃ₐ[F] K) :
    (algebraMap O K).comp (fixedFieldIntegerAlgAut F σ).toRingHom =
      σ.toRingHom.comp (algebraMap O K) :=
  RingHom.ext (fun x =>
    Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut_coe F σ x)

/-- The coefficient Galois action on the given generic Lie algebra. -/
def torusGenericLieConjugate (σ : K ≃ₐ[F] K) :
    GenericLie O (T).toGrp ≃+ GenericLie O (T).toGrp :=
  (GenericLie.equiv O (T).toGrp).toAddEquiv.trans
    ((Lie.baseChangeGaloisEquiv F K S.toGrp σ).toAddEquiv.trans
      (GenericLie.equiv O (T).toGrp).symm.toAddEquiv)

/-- Stability of the actual Lie lattices follows from descent of the smooth models. -/
theorem minimalCongruentLie_mem_galois (hD : MinimalCongruentUnramifiedDescentStatement.{u})
    (d : ℝ≥0) (σ : K ≃ₐ[F] K) {X : GenericLie O (T).toGrp}
    (hX : X ∈ minimalCongruentLie F T hT d) :
    torusGenericLieConjugate F S σ X ∈ minimalCongruentLie F T hT d := by
  let N := minimalCongruentModel F T hT d
  obtain ⟨M, hM, ⟨e⟩, _⟩ := (hD F S hS d).2 N.val N.property.1 N.property.2.2
  have hp : M.baseChangeUnramified.integralPoints = minimalCongruentPoints F T hT d :=
    e.integralPoints_eq.trans N.property.2.2
  have hP : M.baseChangeUnramified.IsSmooth := M.isSmooth_baseChange O K hM
  have hL := lieLattice_eq_minimalCongruentLie F T hT d hP hp
  rw [← hL] at hX ⊢
  obtain ⟨Y, rfl⟩ := (M.baseChangeUnramified.mem_lieLattice _).mp hX
  exact ⟨M.coefficientConjugateLie O K (fixedFieldIntegerAlgAut F σ) Y,
    M.lieMap_coefficientConjugateLie O K (fixedFieldIntegerAlgAut F σ) σ
      (integerConjugation_commutes F σ) Y⟩

omit [IsAffine S.X.left] in
private theorem levelLieLattice_eq_of_basePoints (h𝔩 : CongruenceModelLieLatticeStatement.{u})
    (r : ℝ≥0) (hr : 1 ≤ r)
    (P : IntegralModel O K (T).toGrp) (hP : P.IsSmooth)
    (hp : P.integralPoints = minimalCongruentPoints F T hT (torusMoyPrasadBase r)) :
    P.lieLatticeAt (torusMoyPrasadLevel r hr) = minimalCongruentLie F T hT r := by
  have hh := smul_lieLattice_eq_minimalCongruentLie F T hT h𝔩 (torusMoyPrasadBase r)
    (torusMoyPrasadLevel r hr : ℕ) (M := P) hP hp
  rwa [torusMoyPrasadBase_add_level] at hh

attribute [local irreducible] minimalCongruentModel IntegralModel.congruenceLieHom

set_option maxHeartbeats 2900000 in
private theorem integerMoyPrasad_conjugateRepresentatives
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hs : s ≤ r + ⌊r⌋₊)
    (M : IntegralModel ↥𝒪[F] F S.toGrp) (hM : M.IsSmooth)
    (hp : M.baseChangeUnramified.integralPoints =
      minimalCongruentPoints F T hT (torusMoyPrasadBase r))
    (σ : K ≃ₐ[F] K) (g g' : minimalCongruentPoints F T hT r)
    (hg' : g'.val = rationalConjugate F K S.toGrp σ g.val) :
    ∃ Z Z' : minimalCongruentLie F T hT r,
      Z'.val = torusGenericLieConjugate F S σ Z.val ∧
        minimalCongruentMoyPrasadHom F T hT h𝔩 r s hr hs g =
          Multiplicative.ofAdd (Submodule.Quotient.mk Z) ∧
        minimalCongruentMoyPrasadHom F T hT h𝔩 r s hr hs g' =
          Multiplicative.ofAdd (Submodule.Quotient.mk Z') := by
  let d := torusMoyPrasadBase r
  let n := torusMoyPrasadLevel r hr
  let α := fixedFieldIntegerAlgAut F σ
  let P := M.baseChangeUnramified
  have hP : P.IsSmooth := M.isSmooth_baseChange O K hM
  have hCg : P.congruenceSubgroupAt n = minimalCongruentPoints F T hT r := by
    have h := congruenceSubgroupAt_eq_minimalCongruentPoints F T hT d n hP hp
    rw [show d + ((n : ℕ) : ℝ≥0) = r from torusMoyPrasadBase_add_level r hr] at h
    exact h
  obtain ⟨x, hx, hxg⟩ := hCg.ge g.property
  let u : P.congruenceKernelAt n := ⟨x, hx⟩
  let u' := M.coefficientConjugateKernel O K α n u
  have hxg' : P.integralPointMap u'.val = g'.val :=
    calc
      _ = rationalConjugate F K S.toGrp σ (P.integralPointMap x) :=
        M.integralPointMap_coefficientConjugateSection O K α σ
          (integerConjugation_commutes F σ) x
      _ = g'.val := (congrArg (rationalConjugate F K S.toGrp σ) hxg).trans hg'.symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let b := integerToFixedField F π
  have hSpan : IsLocalRing.maximalIdeal O ^ (n : ℕ) = Ideal.span {b ^ (n : ℕ)} := by
    rw [maximalIdeal_before_eq_span_uniformizer F hπ, Ideal.span_singleton_pow]
  let a : (IsLocalRing.maximalIdeal O ^ (n : ℕ) : Ideal O) :=
    ⟨b ^ (n : ℕ), by rw [hSpan]; exact Ideal.subset_span (by simp)⟩
  have ha : α a.val = a.val := by
    change α (b ^ (n : ℕ)) = b ^ (n : ℕ)
    rw [map_pow, show α b = b from α.commutes π]
  have hn : n ≤ 2 * n := by
    rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
    omega
  have h₂n : ((2 * n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
    rw [PNat.mul_coe, PNat.val_ofNat]
  obtain ⟨Y, Y', hYσ, hY, hY'⟩ :=
    M.congruenceLieHom_coefficientConjugateKernel_representatives O K α hP σ
      (integerConjugation_commutes F σ) hn h₂n a hSpan ha u
  have hCL : P.lieLatticeAt n = minimalCongruentLie F T hT r :=
    levelLieLattice_eq_of_basePoints F S hS h𝔩 r hr P hP hp
  let Z : minimalCongruentLie F T hT r := ⟨Y.val, hCL.le Y.property⟩
  let Z' : minimalCongruentLie F T hT r := ⟨Y'.val, hCL.le Y'.property⟩
  have hZσ : Z'.val = torusGenericLieConjugate F S σ Z.val := hYσ
  have hm : minimalCongruentMoyPrasadHom F T hT h𝔩 r s hr hs g =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z) :=
    minimalCongruentMoyPrasadHom_of_model F T hT h𝔩 hF r s hr hs P hP hp.le g Z
      (P.congruenceSubgroupEquiv n u) Y hxg rfl hY
  have hm' : minimalCongruentMoyPrasadHom F T hT h𝔩 r s hr hs g' =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z') :=
    minimalCongruentMoyPrasadHom_of_model F T hT h𝔩 hF r s hr hs P hP hp.le g' Z'
      (P.congruenceSubgroupEquiv n u') Y' hxg' rfl hY'
  exact ⟨Z, Z', hZσ, hm, hm'⟩

/-- The integer-shift Moy–Prasad comparison commutes with coefficient
conjugation, given the descent of the minimal congruent models. This is
the first clause of `MinimalCongruentMoyPrasadGaloisStatement`. -/
theorem minimalCongruentMoyPrasad_integer_galois
    (hD : MinimalCongruentUnramifiedDescentStatement.{u})
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ r + ⌊r⌋₊)
    (σ : K ≃ₐ[F] K)
    (g : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r)
    (hX : minimalCongruentMoyPrasad F T hT h𝔩 hF r s hr hrs hs (QuotientGroup.mk g) =
      Multiplicative.ofAdd (Submodule.Quotient.mk X)) :
    ∃ (hg : rationalConjugate F K S.toGrp σ g.val ∈ minimalCongruentPoints F T hT r)
      (hX' : torusGenericLieConjugate F S σ X.val ∈ minimalCongruentLie F T hT r),
      minimalCongruentMoyPrasad F T hT h𝔩 hF r s hr hrs hs (QuotientGroup.mk ⟨_, hg⟩) =
        Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX'⟩) := by
  let d := torusMoyPrasadBase r
  let N := minimalCongruentModel F T hT d
  obtain ⟨M, hM, ⟨e⟩, _⟩ := (hD F S hS d).2 N.val N.property.1 N.property.2.2
  have hp : M.baseChangeUnramified.integralPoints = minimalCongruentPoints F T hT d :=
    e.integralPoints_eq.trans N.property.2.2
  have hg := (hD F S hS r).1 σ g.val g.property
  let g' : minimalCongruentPoints F T hT r := ⟨_, hg⟩
  obtain ⟨Z, Z', hZσ, hm, hm'⟩ :=
    integerMoyPrasad_conjugateRepresentatives F S hS h𝔩 hF r s hr hs M hM hp σ g g' rfl
  have hdiff : Z.val - X.val ∈ minimalCongruentLie F T hT s := by
    rw [minimalCongruentMoyPrasad_mk, hm] at hX
    have hclasses : (Submodule.Quotient.mk Z : minimalCongruentLieQuotient F T hT r s) =
        Submodule.Quotient.mk X := Multiplicative.ofAdd.injective hX
    have hsub := (Submodule.Quotient.eq _).mp hclasses
    exact hsub
  let X' : minimalCongruentLie F T hT r :=
    ⟨torusGenericLieConjugate F S σ X.val, minimalCongruentLie_mem_galois F S hS hD r σ X.property⟩
  have hdiff' := minimalCongruentLie_mem_galois F S hS hD s σ hdiff
  have hclasses : (Submodule.Quotient.mk Z' : minimalCongruentLieQuotient F T hT r s) =
      Submodule.Quotient.mk X' := by
    apply (Submodule.Quotient.eq _).mpr
    change Z'.val - X'.val ∈ minimalCongruentLie F T hT s
    rw [map_sub, ← hZσ] at hdiff'
    exact hdiff'
  refine ⟨hg, X'.property, ?_⟩
  rw [minimalCongruentMoyPrasad_mk]
  exact hm'.trans (congrArg Multiplicative.ofAdd hclasses)

end Langlands.Geometry.Building
