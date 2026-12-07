import Langlands.BaseChange.CyclicInductionUnramifiedPlaceUnitMatching
import Langlands.TraceFormula.CyclicInductionFiniteLevel
import Langlands.TraceFormula.CyclicInductionAdelicDetCharacter
import Langlands.TraceFormula.GeneralLinearIntegralFamilyCoordinates
import Langlands.TraceFormula.LocalIntegralProduct

/-! # Unit matching outside a finite set of places for cyclic induction -/

noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality
open Langlands.TraceFormula Langlands.Correspondence

namespace Langlands.BaseChange

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

/-- **Unit matching outside a finite set of places.** Let `L/K` be a cyclic extension of
number fields of degree `l` with generator `σ`, `b` a `K`-basis of `L` of algebraic integers,
`χ` a unitary Hecke character of `K` whose kernel is exactly the image of the idele-class norm
from `L` (`χ.HasNormKernel L`), and `e₀ ∈ L^×` with `σ e₀ = (-1)^(m(l-1)) e₀`, `m > 0`.
Assuming `CyclicInductionFundamentalLemmaStatement`, every finite set `T` of places of `K`
lies in a finite set `S₀` such that at every finite place `v ∉ S₀`, for all Haar measures on
`GL_{ml}(K_v)` and `GL_m(K_v ⊗_K L)` giving `GL_{ml}(𝒪_v)` and `GL_m(localIntegers K L v)`
volume one, the characteristic functions of these subgroups match
(`AreWeightedTransferMatching`) for the restriction embedding along `1 ⊗ b`, the local
component at `v` of the adelic character `χ ∘ det` (`cyclicInductionAdelicDetCharacter`) and
the transfer factor `cyclicInductionPlaceFactor b χ hχ σ e₀`. This is the form of the unit
hypothesis of `CyclicInductionUniformTraceComparisonStatement` for this character. -/
def CyclicInductionUnitMatchingFiniteLevelStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u, u} →
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (m l : ℕ), 0 < m →
  ∀ b : Module.Basis (Fin l) K L, (∀ j, ∃ y : 𝓞 L, (y : L) = b j) →
  ∀ (χ : HeckeCharacter K) (hχ : χ.IsUnitary), χ.HasNormKernel L →
  ∀ σ : L ≃ₐ[K] L, IsCyclicAlgebra σ l →
  ∀ e₀ : L, e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (l - 1)) * e₀ →
  ∀ T : Finset (Place K), ∃ S₀ : Finset (Place K), T ⊆ S₀ ∧
    ∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S₀ →
    ∀ (μGv : Measure (GeneralLinear (m * l) (placeCompletion K (.inr v))))
      (μHv : Measure (GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v)))),
      μGv.IsHaarMeasure → μHv.IsHaarMeasure →
      μGv (glUnitSet K (m * l) (.inr v)) = 1 → μHv (localUnitSet K L m (.inr v)) = 1 →
      AreWeightedTransferMatching
        (algebraRestrictionEmbedding
          (show Module.Basis (Fin l) (placeCompletion K (.inr v))
            (LocalBaseChangeAlgebra K L (.inr v)) from
              b.baseChange (placeCompletion K (.inr v))) m)
        ((cyclicInductionAdelicDetCharacter K (m * l) χ hχ).comp
          ((AdelicGroupPoints.ofPlace K
            (GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K))
              (.inr v)).comp (localGLEquiv K (m * l) (.inr v)).symm.toMonoidHom))
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) μGv μHv
        ((glUnitSet K (m * l) (.inr v)).indicator 1)
        ((localUnitSet K L m (.inr v)).indicator 1)

set_option maxHeartbeats 1600000 in
/-- Proof of `CyclicInductionUnitMatchingFiniteLevelStatement`: outside the finite level of
`cyclicInductionFiniteLevel` and the places where `1 ⊗ b` fails to be an integral basis,
`areWeightedTransferMatching_unramifiedPlaceUnit` applies. -/
theorem cyclicInductionUnitMatchingFiniteLevel :
    CyclicInductionUnitMatchingFiniteLevelStatement.{u} := by
  classical
  intro hFL K L _ _ _ _ _ _ m l hm b hbint χ hχ hχnorm σ hσ e₀ he₀ne hEig T
  obtain ⟨S, -, -, hS⟩ := cyclicInductionFiniteLevel (F := K) (E := L) ∅ ∅ χ e₀ (m * l)
  let e : Fin l ≃ ULift.{u} (Fin l) := Equiv.ulift.symm
  have hB := GeneralLinearIntegralFamily.eventually_mem_localIntegers_iff (b.reindex e)
    fun j => by rw [Module.Basis.reindex_apply]; exact hbint _
  let B := (Filter.eventually_cofinite.mp hB).toFinset
  refine ⟨T ∪ (S ∪ B).image Sum.inr, Finset.subset_union_left, ?_⟩
  intro v hv μGv μHv hG hH hμG hμH
  have hvS : v ∉ S := fun h => hv (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_union_left _ h)))
  have hvB : v ∉ B := fun h => hv (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_union_right _ h)))
  obtain ⟨-, hℓ, hw⟩ := hS v hvS
  have hbv : ∀ y : LocalBaseChangeAlgebra K L (.inr v), y ∈ localIntegers K L v ↔
      ∀ i, (b.baseChange (placeCompletion K (.inr v))).repr y i ∈
        v.adicCompletionIntegers K := by
    have hbase : b.baseChange (placeCompletion K (.inr v)) =
        (Algebra.TensorProduct.basis (placeCompletion K (.inr v)) (b.reindex e)).reindex
          e.symm :=
      Module.Basis.eq_of_apply_eq fun i => by simp
    have h : ∀ z : LocalBaseChangeAlgebra K L (.inr v), z ∈ localIntegers K L v ↔ ∀ j,
        (Algebra.TensorProduct.basis (placeCompletion K (.inr v)) (b.reindex e)).repr z j ∈
          v.adicCompletionIntegers K := by
      by_contra hn
      exact hvB ((Set.Finite.mem_toFinset _).mpr hn)
    intro y
    rw [hbase, h y]
    exact e.forall_congr_right.symm
  have hint (x : L) (hx : ∀ w : FinitePlacesAbove L v,
      algebraMap L (FiniteCompletion L w.1) x ∈ w.1.adicCompletionIntegers L) :
      (Algebra.TensorProduct.includeRight x : LocalBaseChangeAlgebra K L (.inr v)) ∈
        localIntegers K L v := by
    refine (mem_localIntegers_iff_finiteTensorCoordinates K L v _).mpr fun q => ?_
    change finiteTensorMap v (1 ⊗ₜ[K] x) q ∈ _
    rw [finiteTensorMap_one_tmul]
    exact hx q
  have hω : (cyclicInductionAdelicDetCharacter K (m * l) χ hχ).comp
      ((AdelicGroupPoints.ofPlace K
        (GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K))
          (.inr v)).comp (localGLEquiv K (m * l) (.inr v)).symm.toMonoidHom) =
      (cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant :=
    MonoidHom.ext fun g => cyclicInductionAdelicDetCharacter_ofPlace K (m * l) χ hχ (.inr v) g
  rw [hω]
  exact areWeightedTransferMatching_unramifiedPlaceUnit v hFL hm b χ hχ hχnorm σ hσ e₀ he₀ne
    hEig (fun w => (hw w).1) hℓ hbv (hint e₀ fun w => (hw w).2.1)
    (hint e₀⁻¹ fun w => (hw w).2.2) μGv hμG μHv hμH

end Langlands.BaseChange
