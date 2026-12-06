import Langlands.Representation.Archimedean.CompactCharacterIntertwiner
import Langlands.Representation.Archimedean.OrthogonalGroupAveraging
import Langlands.Representation.CompactRepresentativeWeights
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Irreducible

/-!
# A projection from a compact matrix coefficient

An occurring irreducible type of finite multiplicity gives a nonzero finite-rank
idempotent by averaging a normalized inverse matrix coefficient.
-/

noncomputable section

open MeasureTheory
open Langlands.CompactRepresentativeWeights Langlands.FiniteVectors

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (τ : Representation ℂ K W) (hτ : Continuous fun p : K × W => τ p.1 p.2)

omit [IsTopologicalGroup K] in
include hτ in
private theorem continuous_coefficient (ℓ : W →ₗ[ℂ] ℂ) (w : W) :
    Continuous fun k : K => ℓ (τ k w) :=
  ℓ.continuous_of_finiteDimensional.comp (hτ.comp (continuous_id.prodMk continuous_const))

private def inverseCoefficient (ℓ : W →ₗ[ℂ] ℂ) : W →ₗ[ℂ] C(K, ℂ) where
  toFun w := ⟨fun k => ℓ (τ k⁻¹ w), (continuous_coefficient τ hτ ℓ w).comp continuous_inv⟩
  map_add' v w := by ext k; simp
  map_smul' c w := by ext k; simp

private theorem inverseCoefficient_finite (ℓ : W →ₗ[ℂ] ℂ) (w : W) :
    IsFiniteVector leftRegular (inverseCoefficient τ hτ ℓ w) := by
  apply Submodule.finiteDimensional_of_le (S₂ := (inverseCoefficient τ hτ ℓ).range)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  refine ⟨τ k w, ?_⟩
  ext t
  change ℓ (τ t⁻¹ (τ k w)) = ℓ (τ (k⁻¹ * t)⁻¹ w)
  rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

variable [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

private def boundedType : K →* (W →L[ℂ] W) where
  toFun k := (τ k).toContinuousLinearMap
  map_one' := by ext w; exact LinearMap.congr_fun τ.map_one w
  map_mul' k t := by ext w; exact LinearMap.congr_fun (τ.map_mul k t) w

include hτ in
private theorem exists_coefficient_fixedVector [Nontrivial W] [τ.IsIrreducible] :
    ∃ (ℓ : W →ₗ[ℂ] ℂ) (w : W), w ≠ 0 ∧
      (∫ k, ℓ (τ k⁻¹ w) • τ k w ∂ν) = w := by
  classical
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  let b := Module.finBasis ℂ W
  have hb : IsContinuousRepresentation (boundedType τ) := hτ
  let A (i : Fin (Module.finrank ℂ W)) : τ.IntertwiningMap τ :=
    (compactCharacterIntertwiner ν (boundedType τ) hb τ
      (continuous_coefficient τ hτ) (b.coord i) (b i)).intertwiningMap_of_isIntertwiningMap
        τ τ (compactCharacterIntertwiner_apply_action ν (boundedType τ) hb τ
          (continuous_coefficient τ hτ) (b.coord i) (b i))
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hsum : (∑ i, A i v) = v := by
    change (∑ i, ∫ k, b.coord i (τ k⁻¹ v) • τ k (b i) ∂ν) = v
    have hint (i : Fin (Module.finrank ℂ W)) :
        Integrable (fun k : K => b.coord i (τ k⁻¹ v) • τ k (b i)) ν :=
      (((continuous_coefficient τ hτ (b.coord i) v).comp continuous_inv).smul
        (hτ.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum _ fun i _ => hint i]
    have hpoint (k : K) : (∑ i, b.coord i (τ k⁻¹ v) • τ k (b i)) = v := by
      calc
        (∑ i, b.coord i (τ k⁻¹ v) • τ k (b i)) =
            τ k (∑ i, b.repr (τ k⁻¹ v) i • b i) := by
          simp only [map_sum, map_smul, Module.Basis.coord_apply]
        _ = v := by rw [b.sum_repr, Representation.self_inv_apply]
    simp only [hpoint, integral_const, probReal_univ, one_smul]
  obtain ⟨i, hi⟩ : ∃ i, A i v ≠ 0 := by
    by_contra! h
    exact hv (hsum.symm.trans (Finset.sum_eq_zero fun i _ => h i))
  obtain ⟨c, hc⟩ :=
    (_root_.Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := τ)).2 (A i)
  have hscalar (w : W) : A i w = c • w :=
    (congrArg (fun T : τ.IntertwiningMap τ => T w) hc).symm
  have hc₀ : c ≠ 0 := by
    intro hc₀
    exact hi (by rw [hscalar, hc₀, zero_smul])
  refine ⟨c⁻¹ • b.coord i, b i, b.ne_zero i, ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, integral_smul]
  change c⁻¹ • A i (b i) = b i
  rw [hscalar, smul_smul, inv_mul_cancel₀ hc₀, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (σ : K →* (E →L[ℂ] E)) (hσ : IsContinuousRepresentation σ)

local notation "σₗ" => ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp σ

include hτ in
/-- A finite-multiplicity irreducible type embedded in a continuous compact
representation supplies a finite-translation weight whose average is a nonzero
finite-rank idempotent. -/
theorem exists_compactAverage_projection [Nontrivial W] [τ.IsIrreducible]
    [FiniteDimensional ℂ (τ.IntertwiningMap σₗ)]
    (j : τ.IntertwiningMap σₗ) (hj : Function.Injective j) :
    ∃ a : C(K, ℂ), IsFiniteVector leftRegular a ∧
      let Q := compactAverage ν hσ a
      Q ≠ 0 ∧ (∀ x, Q (Q x) = Q x) ∧ FiniteDimensional ℂ Q.toLinearMap.range := by
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  obtain ⟨ℓ, w, hw, hfixed⟩ := exists_coefficient_fixedVector τ hτ ν
  let a := inverseCoefficient τ hτ ℓ w
  let Q := compactAverage ν hσ a
  have hQ (x : E) : ∃ T : τ.IntertwiningMap σₗ, T w = Q x := by
    let L := compactCharacterIntertwiner ν σ hσ τ (continuous_coefficient τ hτ) ℓ x
    exact ⟨L.intertwiningMap_of_isIntertwiningMap τ σₗ
      (compactCharacterIntertwiner_apply_action ν σ hσ τ (continuous_coefficient τ hτ) ℓ x), rfl⟩
  have hintertwiner (T : τ.IntertwiningMap σₗ) : Q (T w) = T w := by
    let L := T.toLinearMap.toContinuousLinearMap
    have hc : Continuous (fun k : K => a k • τ k w) :=
      a.continuous.smul (hτ.comp (continuous_id.prodMk continuous_const))
    have hint : Integrable (fun k : K => a k • τ k w) ν :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      Q (T w) = ∫ k, L (a k • τ k w) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k => by
          change a k • σ k (T w) = T (a k • τ k w)
          rw [map_smul, T.isIntertwining]
          rfl
      _ = T (∫ k, a k • τ k w ∂ν) := L.integral_comp_comm hint
      _ = T w := congrArg (fun y => T y) hfixed
  refine ⟨a, inverseCoefficient_finite τ hτ ℓ w, ?_, ?_, ?_⟩
  · intro h
    change Q = 0 at h
    have hz := hintertwiner j
    rw [h, zero_apply] at hz
    exact hw (hj (hz.symm.trans (map_zero j).symm))
  · intro x
    obtain ⟨T, hT⟩ := hQ x
    rw [← hT]
    exact hintertwiner T
  · let ev : τ.IntertwiningMap σₗ →ₗ[ℂ] E :=
      { toFun := fun T => T w
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let : FiniteDimensional ℂ ev.range := LinearMap.finiteDimensional_range ev
    apply Submodule.finiteDimensional_of_le (S₂ := ev.range)
    rintro _ ⟨x, rfl⟩
    exact hQ x

end Langlands.Archimedean
