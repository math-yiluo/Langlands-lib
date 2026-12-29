import Langlands.Stabilization.Local.SpectralChange
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof

/-! # Transport of coefficients on dual height tori -/

noncomputable section
open MeasureTheory Classical
namespace Langlands.Stabilization.Local
open Spectral WeightedPadic Schwartz.TorusCoordinates

universe u v
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {W : Type v} [AddCommGroup W] [Module ℝ W] {Γ : AddSubgroup W}

private theorem separate_phases (hΛ : FullLattice Λ) {t s : RealTorus Λ}
    (h : ∀ x : Λ, phase x t = phase x s) : t = s := by
  obtain ⟨n, b, hb⟩ := hΛ
  apply (torusHomeo hb).injective
  funext j
  apply Subtype.ext
  exact h ⟨b j, (mem_iff hb).mpr (Submodule.subset_span ⟨j, rfl⟩)⟩

private theorem extend_lattice (hΛ : FullLattice Λ) (p : Λ →+ Γ) :
    ∃ L : V →ₗ[ℝ] W, ∀ x : Λ, L x = (p x : W) := by
  obtain ⟨n, b, hb⟩ := hΛ
  let a (j : Fin n) : Λ := ⟨b j, (mem_iff hb).mpr (Submodule.subset_span ⟨j, rfl⟩)⟩
  let L := b.constr ℝ (fun j => (p (a j) : W))
  refine ⟨L, fun x => ?_⟩
  obtain ⟨m, hm⟩ := exists_latticeVec hb x.property
  have hx : x = ∑ j, m j • a j := by
    apply Subtype.ext
    rw [← hm, latticeVec]
    change _ = Λ.subtype (∑ j, m j • a j)
    simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
    rfl
  rw [hx]
  change L (Λ.subtype (∑ j, m j • a j)) = Γ.subtype (p (∑ j, m j • a j))
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hl : L (Λ.subtype (a j)) = Γ.subtype (p (a j)) :=
    b.constr_basis ℝ (fun i => (p (a i) : W)) j
  rw [hl]

private theorem pull_phase (hΛ : FullLattice Λ) (p : Λ →+ Γ) :
    ∃ d : RealTorus Γ →+ RealTorus Λ, DualProjection p d ∧ Continuous d := by
  obtain ⟨L, hl⟩ := extend_lattice hΛ p
  let P : (W →ₗ[ℝ] ℝ) →+ (V →ₗ[ℝ] ℝ) :=
    ⟨⟨fun f => f.comp L, rfl⟩, fun _ _ => rfl⟩
  have hp : periods Γ ≤ (periods Λ).comap P := by
    intro f hf x
    change ∃ k : ℤ, f (L x) = _
    rw [hl]
    exact hf (p x)
  have hc : Continuous P := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun x => continuous_eval (L x)
  let d := QuotientAddGroup.map (periods Γ) (periods Λ) P hp
  refine ⟨d, ?_, ?_⟩
  · intro x t
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective t
    unfold d
    rw [QuotientAddGroup.map_mk, phase_mk, phase_mk]
    simp only [P, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.comp_apply, hl]
  · apply (QuotientAddGroup.isQuotientMap_mk (periods Γ)).continuous_iff.mpr
    exact QuotientAddGroup.continuous_mk.comp hc

theorem spectralChange : SpectralChangeStatement.{u,v} := by
  intro V _ _ Λ W _ _ Γ e hΛ hΓ
  obtain ⟨d, hd, hc⟩ := pull_phase hΛ e.toAddMonoidHom
  obtain ⟨r, hr, _⟩ := pull_phase hΓ e.symm.toAddMonoidHom
  have hl : Function.LeftInverse r d := by
    intro t
    apply separate_phases hΓ
    intro x
    rw [hr, hd]
    simp
  have hi : Function.RightInverse r d := by
    intro t
    apply separate_phases hΛ
    intro x
    rw [hd, hr]
    simp
  refine ⟨d, hd, ?_, hc, ⟨hl.injective, hi.surjective⟩, ?_⟩
  · intro d' hd'
    exact AddMonoidHom.ext fun t => separate_phases hΛ fun x => (hd' x t).trans (hd x t).symm
  intro σ _ _ τ _ _
  have := (spectralMeasure Γ hΓ).1
  have := (spectralMeasure Λ hΛ).2.1
  have hmap : MeasurePreserving d τ σ := by
    refine ⟨hc.measurable, (spectralMeasure Λ hΛ).2.2.1.unique ⟨?_, ?_⟩
      ⟨inferInstance, inferInstance⟩⟩
    · exact Measure.isAddHaarMeasure_map_of_isFiniteMeasure τ d hc hi.surjective
    · exact (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance
  refine ⟨hmap, fun J x => ?_⟩
  unfold Schwartz.torusCoefficient WeightedPadic.heightCoefficient
  rw [← hmap.integral_comp (hc.isClosedEmbedding hl.injective).measurableEmbedding]
  have eq (t : RealTorus Γ) : phase (-x) (d t) = phase (-e x) t := by
    rw [hd, map_neg]
    rfl
  simp only [Function.comp_apply, eq, mul_comm]

end Langlands.Stabilization.Local
