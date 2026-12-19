import Langlands.Representation.RealReductive.ParabolicSplitBlock

/-! # Translation of normalized induction via the split weight filtration -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra Langlands.Algebra.HarishChandra
open scoped TensorProduct
open private centerFinite_tensor from
  Langlands.Representation.RealReductive.HarishChandraTranslationExactness
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)
  (F : HilbertRepresentation.{v,max u v w} G)

local notation "E" => P.realParabolicTensorFactor (GKModule.toPairModule (hilbertGKModule R F))

/-- The zero Levi action on the split weight space of a tensor factor. -/
def splitWeightFactor (μ : P.ComplexDual) : GKModule.{u,v,max u v w} P.zeroLevi :=
  P.layerModule (P.splitWeightModule E μ)

variable [FiniteDimensional ℂ F.Space]

instance (μ : P.ComplexDual) : FiniteDimensional ℂ (P.splitWeightFactor F μ).Space := by
  let : FiniteDimensional ℂ (E).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  change FiniteDimensional ℂ (P.splitWeightSpace E μ)
  infer_instance

theorem inducingTensorFiltration_layer [ConnectedSpace G] (hi : F.IsIrreducible)
    (σ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (i : P.SplitWeight E) :
    P.layerModule ((P.inducingTensorFiltration F hi σ ν).layer i) =
      (hilbertGKModule P.zeroLevi σ).tensor (P.splitWeightFactor F i.val) := rfl

set_option maxHeartbeats 600000 in
theorem isolatedCoefficient_of_uniqueSplitBlock [ConnectedSpace G]
    (hi : F.IsIrreducible) (hM : P.zeroLevi.IsInnerType)
    (p : R.envelopingCenter →ₐ[ℂ] Subalgebra.center ℂ
      (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] P.leviLieSubalgebra)))
    (hp : ∀ z : R.envelopingCenter,
      z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
        generatorRightIdeal P.complexNilradical.toSubmodule)
    (σ τ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hσ : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    (i : P.SplitWeight E) (γ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ)
    (he : ((hilbertGKModule P.zeroLevi σ).translation (P.splitWeightFactor F i.val) γ hM).IsEquivalent
      (hilbertGKModule P.zeroLevi τ))
    (honly : ∀ (j : P.SplitWeight E) (δ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ),
      generalizedEigenspace ((hilbertGKModule P.zeroLevi σ).tensor
        (P.splitWeightFactor F j.val)).lieAction δ ≠ ⊥ →
      P.inducedBlockCharacter p (ν + j.val) δ = P.inducedBlockCharacter p (ν + i.val) γ →
      j = i ∧ δ = γ) :
    P.IsolatedCoefficientSubquotient (P.inducingTensor (hilbertGKModule R F).toPairModule σ ν)
      (P.realParabolicCoefficient (realParabolicInducingHC.{u,v,max u w} P τ) (ν + i.val))
      (P.inducedBlockCharacter p (ν + i.val) γ) := by
  let : FiniteDimensional ℂ (E).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  let χ := P.inducedBlockCharacter p (ν + i.val) γ
  have hσ' : (hilbertGKModule P.zeroLevi σ).IsAdmissible :=
    isAdmissibleGKModule_of_isHarishChandraModuleOf hσ
      (isHarishChandraModuleOf_harishChandra P.zeroLevi σ.toFrechet)
  let D := P.inducingTensorFiltration F hi σ ν
  have hlay (j) : P.layerModule (D.layer j) =
      (hilbertGKModule P.zeroLevi σ).tensor (P.splitWeightFactor F j.val) :=
    P.inducingTensorFiltration_layer F hi σ ν j
  have hparam (j) : D.parameter j = ν + j.val := P.inducingTensorFiltration_parameter F hi σ ν j
  let C := fun X : GKModule.{u,v,max u v w} P.zeroLevi =>
    ∀ x, IsEnvelopingCenterFinite P.zeroLevi X.lieAction x
  have hfin (j : P.SplitWeight E) : C (P.layerModule (D.layer j)) := by
    rw [hlay]
    exact centerFinite_tensor (X := hilbertGKModule P.zeroLevi σ) (P.splitWeightFactor F j.val) hM hσ'
  let N := fun (X : GKModule.{u,v,max u v w} P.zeroLevi)
    (δ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ) => generalizedEigenspace X.lieAction δ ≠ ⊥
  have htest (j : P.SplitWeight E) (δ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ) :
      N (P.layerModule (D.layer j)) δ →
      P.inducedBlockCharacter p (D.parameter j) δ = χ → j = i ∧ δ = γ := by
    rw [hlay, hparam]
    exact honly j δ
  have heq : ((P.layerModule (D.layer i)).generalizedCentralBlock γ hM).IsEquivalent
      (P.layerModule (realParabolicInducingHC.{u,v,max u w} P τ)) := by
    rw [hlay]
    exact he
  have hl := D.isolatedCoefficient_of_uniqueBlock p hp χ hM hfin i γ htest
    (realParabolicInducingHC.{u,v,max u w} P τ) heq (P.inducingTensorFiltration_lift F hi σ ν i)
  rw [hparam] at hl
  exact hl

set_option maxHeartbeats 400000 in
attribute [local irreducible] normalizedInduction

/-- If a unique split weight and zero Levi block produce the translated
central character, induction of the translated coefficient realizes the whole
translation of the induction. -/
theorem translation_normalizedInduction_of_uniqueSplitBlock [ConnectedSpace G]
    (hi : F.IsIrreducible) (hI : R.IsInnerType) (hM : P.zeroLevi.IsInnerType)
    (p : R.envelopingCenter →ₐ[ℂ] Subalgebra.center ℂ
      (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] P.leviLieSubalgebra)))
    (hp : ∀ z : R.envelopingCenter,
      z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
        generatorRightIdeal P.complexNilradical.toSubmodule)
    (σ τ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hσ : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    (hτ : IsAdmissibleLC τ.action P.zeroLevi.maximalCompact)
    (i : P.SplitWeight E) (γ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ)
    (hγ : HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi τ.toFrechet γ)
    (he : ((hilbertGKModule P.zeroLevi σ).translation (P.splitWeightFactor F i.val) γ hM).IsEquivalent
      (hilbertGKModule P.zeroLevi τ))
    (honly : ∀ (j : P.SplitWeight E) (δ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ),
      generalizedEigenspace ((hilbertGKModule P.zeroLevi σ).tensor
        (P.splitWeightFactor F j.val)).lieAction δ ≠ ⊥ →
      P.inducedBlockCharacter p (ν + j.val) δ = P.inducedBlockCharacter p (ν + i.val) γ →
      j = i ∧ δ = γ) :
    ((hilbertGKModule R (P.normalizedInduction σ ν)).translation (hilbertGKModule R F)
      (P.inducedBlockCharacter p (ν + i.val) γ) hI).IsEquivalent
        (hilbertGKModule R (P.normalizedInduction τ (ν + i.val))) := by
  let : FiniteDimensional ℂ (hilbertGKModule R F).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  exact translation_normalizedInduction_of_isolatedCoefficient.{u,v,w} P
    (χ := P.inducedBlockCharacter p (ν + i.val) γ) σ τ ν (ν + i.val)
    (hilbertGKModule R F) hI hσ hτ (P.mem_inducedBlock p hp τ (ν + i.val) γ hI hγ)
    (P.isolatedCoefficient_of_uniqueSplitBlock F hi hM p hp σ τ ν hσ i γ he honly)

end Langlands.RealReductive.ParabolicPair
