import Langlands.Analysis.Local.PolynomialZeroSet
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Null sets of Haar measures on finite-dimensional spaces over a local field -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.RegularNull

open MeasureTheory Measure

universe u v

/-- No point of a nonarchimedean local field is isolated. -/
theorem nhdsNE_neBot (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (x : F) : (nhdsWithin x {x}ᶜ).NeBot := by
  refine ⟨fun h => ?_⟩
  have hx : IsOpen ({x} : Set F) := (isOpen_singleton_iff_punctured_nhds x).mpr h
  have hopen : IsOpen ({0} : Set F) := by
    convert hx.preimage (continuous_id.add_const x) using 1
    ext y
    simp
  have hzero : ({0} : Set F) ∈ nhds (0 : F) := hopen.mem_nhds (by simp)
  obtain ⟨r, hr, hball⟩ :=
    (IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff.mp hzero
  obtain ⟨γ, hγ, hγ1⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := F)
  obtain ⟨y, hy⟩ := ValuativeRel.valuation_surjective (r * γ)
  have hyr : ValuativeRel.valuation F y < r := by
    rw [hy]
    simpa using mul_lt_mul_of_pos_left hγ1 (zero_lt_iff.mpr hr)
  have hy0 : y = 0 := Set.mem_singleton_iff.mp (hball hyr)
  have hpos : 0 < r * γ := mul_pos (zero_lt_iff.mpr hr) hγ
  have hmul : r * γ = 0 := by simpa [hy0] using hy.symm
  exact hpos.ne' hmul

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type v} [AddCommGroup V] [Module F V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [BorelSpace V]

/-- A nonzero polynomial in linear coordinates is nonzero almost everywhere for every additive
Haar measure. -/
theorem ae_eval_ne_zero {m : ℕ} (e : V ≃L[F] (Fin m → F)) (μ : Measure V) [μ.IsAddHaarMeasure]
    (p : MvPolynomial (Fin m) F) (hp : p ≠ 0) :
    ∀ᵐ x ∂μ, MvPolynomial.eval (e x) p ≠ 0 := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := nhdsNE_neBot F (0 : F)
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : LocallyCompactSpace V := e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology V := e.toHomeomorph.isEmbedding.secondCountableTopology
  let νF : Measure F := Measure.addHaar
  let νc : Measure (Fin m → F) := Measure.pi fun _ => νF
  have : νc.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let ν : Measure V := νc.map e.symm
  have : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map νc
  have hc : Continuous fun x : V => MvPolynomial.eval (e x) p :=
    (MvPolynomial.continuous_eval p).comp e.continuous
  have hν : ∀ᵐ x ∂ν, MvPolynomial.eval (e x) p ≠ 0 := by
    rw [ae_map_iff e.symm.continuous.measurable.aemeasurable
      (isOpen_ne_fun hc continuous_const).measurableSet]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using Analysis.ae_eval_ne_zero νF m p hp
  exact (Measure.absolutelyContinuous_isAddHaarMeasure μ ν).ae_le hν

/-- A proper subspace is null for every additive Haar measure. -/
theorem measure_submodule_eq_zero {m : ℕ} (e : V ≃L[F] (Fin m → F)) (μ : Measure V)
    [μ.IsAddHaarMeasure] (W : Submodule F V) (hW : W ≠ ⊤) : μ W = 0 := by
  classical
  obtain ⟨ℓ, hℓ, hWℓ⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hW)
  let p : MvPolynomial (Fin m) F :=
    ∑ j, MvPolynomial.C (ℓ (e.symm (fun k => if j = k then 1 else 0))) * MvPolynomial.X j
  have hev (x : V) : MvPolynomial.eval (e x) p = ℓ x := by
    have h1 : ℓ x = (ℓ.comp (e.symm : (Fin m → F) →ₗ[F] V)) (e x) := by simp
    rw [h1, LinearMap.pi_apply_eq_sum_univ]
    simp only [p, _root_.map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      LinearMap.comp_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl
  have hp : p ≠ 0 := by
    intro h
    apply hℓ
    ext x
    rw [← hev x, h, map_zero, LinearMap.zero_apply]
  have h := ae_iff.mp (ae_eval_ne_zero e μ p hp)
  refine measure_mono_null (fun x hx => ?_) h
  change ¬MvPolynomial.eval (e x) p ≠ 0
  rw [hev x, not_not]
  exact hWℓ hx

section Coordinates

variable {R : Type u} [Field R] [TopologicalSpace R] [IsTopologicalRing R]
  {M : Type v} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsModuleTopology R M]

/-- A subspace of a finite-dimensional space with its module topology, with the subspace
topology, is linearly homeomorphic to a coordinate space. -/
theorem nonempty_coordinates [FiniteDimensional R M] (W : Submodule R M) :
    Nonempty (W ≃L[R] (Fin (Module.finrank R W) → R)) := by
  have : IsTopologicalAddGroup M := IsModuleTopology.isTopologicalAddGroup R M
  have : ContinuousSMul R M := IsModuleTopology.toContinuousSMul R M
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let b := (Module.finBasis R W).equivFun
  let π : M →ₗ[R] W := Submodule.projectionOnto W W' hW'
  refine ⟨{ toLinearEquiv := b, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · have hc : Continuous (b.toLinearMap ∘ₗ π) := IsModuleTopology.continuous_of_linearMap _
    have he : (fun w : W => b w) = (b.toLinearMap ∘ₗ π) ∘ Subtype.val := by
      funext w
      simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, π,
        Submodule.projectionOnto_apply_left]
    change Continuous fun w : W => b w
    rw [he]
    exact hc.comp continuous_subtype_val
  · have hc : Continuous (W.subtype ∘ₗ b.symm.toLinearMap) :=
      IsModuleTopology.continuous_of_linearMap _
    exact hc.subtype_mk _

end Coordinates

end Langlands.Endoscopy.LieKernel.RegularNull
