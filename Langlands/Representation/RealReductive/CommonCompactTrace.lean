import Langlands.Representation.RealReductive.BiKFiniteTrace
import Langlands.Representation.Archimedean.AdmissibleGKInflation

/-! # A common finite compression for equivariant families of tests -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

namespace Langlands.RealReductive.OrderZero

variable {K E V : Type*} [Group K] [TopologicalSpace K] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] [AddCommGroup V] [Module ℂ V]

/-- The images of all intertwiners from a fixed finite-dimensional continuous
representation into an admissible one lie in a common finite-dimensional stable space. -/
theorem common_space (η : Representation ℂ K E) (ρ : Representation ℂ K V)
    (hc : ∀ (x : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k => ℓ (η k x))
    (ha : IsAdmissibleGKModule ρ) :
    ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ (∀ k x, x ∈ W → ρ k x ∈ W) ∧
      ∀ T : E →ₗ[ℂ] V, (∀ k x, T (η k x) = ρ k (T x)) → ∀ x, T x ∈ W := by
  let := finiteDimensional_intertwiningMap_of_isAdmissible η ρ hc ha
  let b := Module.finBasis ℂ (η.IntertwiningMap ρ)
  let W : Submodule ℂ V := ⨆ i, (b i).toLinearMap.range
  have hw : FiniteDimensional ℂ W := by unfold W; infer_instance
  refine ⟨W, hw, fun k => ?_, fun T hT x => ?_⟩
  · change W ≤ W.comap (ρ k)
    refine iSup_le fun i y hy => ?_
    obtain ⟨x, rfl⟩ := hy
    exact Submodule.mem_iSup_of_mem i ⟨η k x, Representation.IntertwiningMap.isIntertwining η ρ (b i) k x⟩
  · let A : η.IntertwiningMap ρ := ⟨T, fun k => LinearMap.ext (hT k)⟩
    let ev : η.IntertwiningMap ρ →ₗ[ℂ] V :=
      { toFun := fun S => S x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev A ∈ W
    rw [← b.sum_repr A, map_sum]
    exact W.sum_mem fun i _ => by
      rw [map_smul]
      exact W.smul_mem _ (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H L : Subgroup G} (h : L ≤ H) [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [μ.IsHaarMeasure] (π : HilbertRepresentation G)

/-- Every equivariant realization of the same source by compactly supported
continuous functions has the same finite compression available for its traces. -/
theorem common_trace (η : Representation ℂ L E)
    (hc : ∀ (x : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k => ℓ (η k x))
    (ha : Archimedean.IsAdmissible π.action L) :
    ∃ (n : ℕ) (v : Fin n → π.Space), Orthonormal ℂ v ∧
      (∀ k : L, ∀ i, π.action (k : G) (v i) ∈ Submodule.span ℂ (Set.range v)) ∧
      (∀ i, v i ∈ kFiniteVectors (linearRepresentation π.action) L) ∧
      ∀ F : E →ₗ[ℂ] (H → ℂ), (∀ x, Continuous (F x) ∧ HasCompactSupport (F x)) →
        (∀ k x g, F (η k x) g = F x ((Subgroup.inclusion h k)⁻¹ * g)) →
        ∀ x (T : π.Space →L[ℂ] π.Space),
          (∀ y, T y = ∫ g : H, F x g • π.action (g : G) y ∂μ) →
          operatorTrace T = ∑ i, ∫ g : H, F x g * ⟪v i, π.action (g : G) (v i)⟫_ℂ ∂μ := by
  let ρ := (linearRepresentation π.action).comp L.subtype
  obtain ⟨W, hW, hstable, hmem⟩ := common_space η ρ hc ha
  let : CompleteSpace W := FiniteDimensional.complete ℂ _
  let b := stdOrthonormalBasis ℂ W
  let v := fun i => (b i : π.Space)
  have hv : Orthonormal ℂ v := b.orthonormal
  have hs : W ≤ Submodule.span ℂ (Set.range v) := by
    intro x hx
    have Hx := congrArg W.subtype (b.toBasis.sum_repr ⟨x,hx⟩)
    rw [map_sum] at Hx
    rw [← show _ = x from Hx]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨_, v, hv, fun k i => hs (hstable k _ (b i).property), fun i => ?_, ?_⟩
  · rw [mem_kFiniteVectors_iff]
    apply Submodule.finiteDimensional_of_le (S₂ := W)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact hstable k _ (b i).property
  intro F hF he x T hT
  have hi (z : E) (y : π.Space) : Integrable (fun g : H => F z g • π.action (g : G) y) μ :=
    ((hF z).1.smul (π.continuous_action.comp
      (continuous_subtype_val.prodMk continuous_const))).integrable_of_hasCompactSupport
        (hF z).2.smul_right
  have hTW (y : π.Space) : T y ∈ W := by
    let A : E →ₗ[ℂ] π.Space :=
      { toFun := fun z => ∫ g : H, F z g • π.action (g : G) y ∂μ
        map_add' := fun z t => by
          simp only [map_add, Pi.add_apply, add_smul]
          exact integral_add (hi z y) (hi t y)
        map_smul' := fun c z => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
          exact integral_smul c _ }
    rw [hT]
    refine hmem A (fun k z => ?_) x
    change (∫ g : H, F (η k z) g • π.action (g : G) y ∂μ) =
      π.action (k : G) (∫ g : H, F z g • π.action (g : G) y ∂μ)
    rw [← integral_mul_left_eq_self _ (Subgroup.inclusion h k),
      ← (π.action (k : G)).integral_comp_comm (hi z y)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp [he, map_mul])
  let p := T.codRestrict W hTW
  change operatorTrace (W.subtypeL.comp p) = _
  rw [(operatorTrace_finite_compression W.subtypeL p).2, operatorTrace_eq_sum_diagonal b]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪v i, T (v i)⟫_ℂ = _
  rw [hT, ← integral_inner (hi x (v i))]
  simp only [inner_smul_right]

end Langlands.RealReductive.OrderZero
