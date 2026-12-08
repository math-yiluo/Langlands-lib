import Langlands.Analysis.FiniteSpanIntegral
import Langlands.Representation.CompactRepresentativeWeights
import Langlands.Representation.KFiniteDual

/-! # Compact averages in admissible function models -/

noncomputable section

open MeasureTheory Set
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis.FiniteSpanIntegral
open Langlands.CompactRepresentativeWeights FiniteVectors

variable {K V : Type*} [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V)
  (hfin : ∀ v, IsFiniteVector ρ v)
  (hc : ∀ (v : V) (ℓ : Module.Dual ℂ V), Continuous fun k => ℓ (ρ k v))

include hfin hc in
private theorem hasFiniteContinuousSpan_weightedOrbit (a : C(K, ℂ)) (v : V) :
    HasFiniteContinuousSpan (fun k : K => a k • ρ k v) := by
  refine ⟨?_, fun ℓ => ?_⟩
  · refine (Module.Finite.iff_fg.mp (hfin v)).of_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ _ (action_mem_orbitSpan ρ k v)
  · simp only [map_smul, smul_eq_mul]
    exact continuous_mul.comp₂ a.continuous (hc v ℓ)

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsFiniteMeasure ν]

/-- Averaging a finite compact orbit against a continuous weight gives a vector in the
algebraic representation. -/
def algebraicCompactAverage (a : C(K, ℂ)) (v : V) : V :=
  Langlands.Analysis.FiniteSpanIntegral.integral ν _
    (hasFiniteContinuousSpan_weightedOrbit ρ hfin hc a v)

theorem dual_algebraicCompactAverage (a : C(K, ℂ)) (v : V) (ℓ : Module.Dual ℂ V) :
    ℓ (algebraicCompactAverage ρ hfin hc ν a v) = ∫ k, a k * ℓ (ρ k v) ∂ν := by
  simp only [algebraicCompactAverage, dual_integral, map_smul, smul_eq_mul]

/-- For a fixed vector the algebraic compact average depends linearly on the weight. -/
def algebraicCompactAverageWeight (v : V) : C(K, ℂ) →ₗ[ℂ] V where
  toFun a := algebraicCompactAverage ρ hfin hc ν a v
  map_add' a b := by
    apply eq_of_dual_eq
    intro ℓ
    simp only [map_add, dual_algebraicCompactAverage, ContinuousMap.add_apply, add_mul]
    exact integral_add
      ((a.continuous.mul (hc v ℓ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((b.continuous.mul (hc v ℓ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' c a := by
    apply eq_of_dual_eq
    intro ℓ
    simp only [RingHom.id_apply, map_smul, dual_algebraicCompactAverage, ContinuousMap.smul_apply,
      smul_eq_mul, mul_assoc, integral_const_mul]

variable [IsTopologicalGroup K] [ν.IsMulLeftInvariant]

theorem algebraicCompactAverage_leftRegular (v : V) (a : C(K, ℂ)) (k : K) :
    algebraicCompactAverage ρ hfin hc ν (leftRegular k a) v =
      ρ k (algebraicCompactAverage ρ hfin hc ν a v) := by
  apply eq_of_dual_eq
  intro ℓ
  change ℓ (algebraicCompactAverage ρ hfin hc ν (leftRegular k a) v) =
    (ℓ.comp (ρ k)) (algebraicCompactAverage ρ hfin hc ν a v)
  rw [dual_algebraicCompactAverage, dual_algebraicCompactAverage,
    ← integral_mul_left_eq_self (fun q => leftRegular k a q * ℓ (ρ q v)) k]
  simp only [leftRegular_apply, inv_mul_cancel_left, map_mul, Module.End.mul_apply,
    LinearMap.comp_apply]

/-- For a finite-translation weight, averaging an admissible representation has image in a
fixed finite-dimensional space. -/
theorem exists_finiteDimensional_algebraicCompactAverage
    (hadm : IsAdmissibleGKModule ρ) (a : C(K, ℂ)) (ha : IsFiniteVector leftRegular a) :
    ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧
      ∀ v, algebraicCompactAverage ρ hfin hc ν a v ∈ U := by
  let W := orbitSubrepresentation leftRegular a
  let : FiniteDimensional ℂ W.toSubmodule := ha
  let b := Module.finBasis ℂ W.toSubmodule
  have hW (u : W.toSubmodule) : Continuous fun k : K => W.toRepresentation k u := by
    apply Continuous.subtype_mk
    change Continuous fun k : K => leftRegular k (u : C(K, ℂ))
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact u.val.continuous.comp (continuous_fst.inv.mul continuous_snd)
  have hτ : Continuous (KFiniteDual.subMatrix W) := by
    refine continuous_matrix fun i j => ?_
    simp only [KFiniteDual.subMatrix_apply, ← Module.Basis.coord_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp (hW (b j))
  let H := gkIntertwiners ρ _ (KFiniteDual.subMatrix W)
  let : FiniteDimensional ℂ H := hadm _ _ hτ
  refine ⟨LinearMap.range (KFiniteDual.evalSum H), inferInstance, fun v => ?_⟩
  let T := (algebraicCompactAverageWeight ρ hfin hc ν v).comp
    (W.toSubmodule.subtype.comp b.equivFun.symm.toLinearMap)
  have hT : T ∈ H := by
    intro k x
    change algebraicCompactAverage ρ hfin hc ν
        (b.equivFun.symm (KFiniteDual.coordRep W k x) : C(K, ℂ)) v =
      ρ k (algebraicCompactAverage ρ hfin hc ν (b.equivFun.symm x : C(K, ℂ)) v)
    rw [KFiniteDual.equivFun_symm_coordRep]
    exact algebraicCompactAverage_leftRegular ρ hfin hc ν v _ k
  let u : W.toSubmodule := ⟨a, self_mem_orbitSpan leftRegular a⟩
  have hm := KFiniteDual.apply_mem_range_evalSum H hT (b.equivFun u)
  change algebraicCompactAverage ρ hfin hc ν (b.equivFun.symm (b.equivFun u) : C(K, ℂ)) v ∈ _ at hm
  simpa only [LinearEquiv.symm_apply_apply] using hm

end Langlands.Archimedean
