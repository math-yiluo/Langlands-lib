import Langlands.Stabilization.Local.Weighted.StableGermStatement
import Langlands.Stabilization.Local.Weighted.GermsProof

/-! # Stability and lifting for the ordinary germ -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v w

variable (A : Tests.{u,v}) (s : A.Index → A.Index →₀ ℂ)
  {Y : Type*} [TopologicalSpace Y] (p : A.Index → Y) (C : Set Y)

theorem stableRow_mem_regularSpan {i : A.Index} {V : Set A.Index}
    (hi : ∀ j ∈ (s i).support, j ∈ V) : stableRow A s i ∈ regularSpan A V := by
  rw [stableRow, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨j, hi j hj, rfl⟩

theorem stableRow_congr {i : A.Index} {f f' : A.Q}
    (he : ∀ j ∈ (s i).support, A.eval j f = A.eval j f') :
    stableRow A s i f = stableRow A s i f' := by
  simp only [stableRow, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun j hj => congrArg ((s i) j • ·) (he j hj)

theorem stableSpan_le_stableDual (V : Set A.Index) :
    stableSpan A s V ≤ stableDual A s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, _, rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  exact fun _ hf => (Submodule.mem_iInf (fun j => LinearMap.ker (stableRow A s j))).mp hf i

theorem stableRow_tendsto_nearClasses (hcut : StableCutoffs A s p C) :
    Tendsto (stableRow A s) (regularNear A p C) (nearClasses A p C) := by
  intro S hS
  obtain ⟨U, hU, hsub⟩ := (mem_nearClasses A p C S).mp hS
  obtain ⟨W, hW, hWU, hs, _⟩ := hcut U hU
  apply Filter.mem_comap.mpr
  refine ⟨W, hW, fun i hi => hsub (regularSpan_supportedOn A p U ?_)⟩
  exact stableRow_mem_regularSpan A s fun j hj => hWU ((hs i j hj).mpr hi)

/-- It suffices to interpolate representatives of the image of the stable
kernel in the finite-dimensional local test quotient. -/
theorem eventually_stable_germ [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
    {g : Dist A →ₗ[ℂ] Dist A} (hg : ShalikaRepresentative A p C g) :
    ∀ᶠ δ in nearClasses A p C, δ ∈ stableDual A s → g δ ∈ stableDual A s := by
  let N := vanishing A (regularNear A p C)
  let X := (stableKernel A s).map N.mkQ
  let b := Module.finBasis ℂ X
  choose f hf hq using fun i => Submodule.mem_map.mp (b i).property
  have hall : ∀ᶠ δ in nearClasses A p C, ∀ i, g δ (f i) = δ (f i) :=
    eventually_all.mpr fun i => hg.2 (f i)
  filter_upwards [hall] with δ hd hδ
  let φ := N.dualQuotEquivDualAnnihilator.symm ⟨g δ, hg.1 ⟨δ, rfl⟩⟩
  have hz : φ.comp X.subtype = 0 := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hq i]
    change g δ (f i) = 0
    exact (hd i).trans ((Submodule.mem_dualAnnihilator δ).mp hδ (f i) (hf i))
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro x hx
  exact LinearMap.congr_fun hz ⟨N.mkQ x, x, hx, rfl⟩

/-- Cut a test with locally vanishing stable evaluations down to a member
of the global stable kernel without changing its ordinary local class. -/
theorem localize_stable_kernel (hcut : StableCutoffs A s p C) {f : A.Q}
    (hf : ∀ᶠ i in regularNear A p C, stableRow A s i f = 0) :
    ∃ f' ∈ stableKernel A s, f' - f ∈ vanishing A (regularNear A p C) := by
  obtain ⟨U, hU, hu⟩ := Filter.mem_comap.mp hf
  obtain ⟨W, hW, hWU, hs, ht⟩ := hcut U hU
  obtain ⟨f', hin, hout⟩ := ht f
  refine ⟨f', (Submodule.mem_iInf _).mpr fun i => ?_, ?_⟩
  · change stableRow A s i f' = 0
    by_cases hi : p i ∈ W
    · exact (stableRow_congr A s (i := i) (f' := f) fun j hj =>
        hin j ((hs i j hj).mpr hi)).trans (hu (show i ∈ p ⁻¹' U from hWU hi))
    · rw [stableRow_congr A s (f' := 0) (i := i) (f := f') (by
        intro j hj
        rw [map_zero]
        exact hout j (fun h => hi ((hs i j hj).mp h))), map_zero]
  · apply Filter.mem_comap.mpr
    refine ⟨W, hW, fun i hi => ?_⟩
    change A.eval i (f' - f) = 0
    rw [map_sub, hin i hi, sub_self]

/-- Every test annihilating the image of these regular rows is locally
equal to a test in the global stable kernel. -/
theorem stable_rows_detect [TopologicalSpace A.Index] (hp : Continuous p)
    (hc : ∀ f : A.Q, Continuous fun i => stableRow A s i f)
    (hcut : StableCutoffs A s p C) {g : Dist A →ₗ[ℂ] Dist A}
    (hg : ShalikaRepresentative A p C g)
    {V : Set A.Index} (hV : Dense V) {W : Set Y} (hW : W ∈ 𝓝ˢ C)
    {f : A.Q} (hf : f ∈ ((stableSpan A s (p ⁻¹' W ∩ V)).map g).dualCoannihilator) :
    ∃ f' ∈ stableKernel A s, f' - f ∈ vanishing A (regularNear A p C) := by
  apply localize_stable_kernel A s p C hcut
  have he := (stableRow_tendsto_nearClasses A s p C hcut).eventually (hg.2 f)
  obtain ⟨U, hU, hu⟩ := Filter.mem_comap.mp he
  obtain ⟨B, ho, hb, hsub⟩ := mem_nhdsSet_iff_exists.mp (inter_mem hW hU)
  have hz : (p ⁻¹' B) ∩ V ⊆ {i | stableRow A s i f = 0} := by
    intro i hi
    obtain ⟨hiW, hiU⟩ := hsub hi.1
    change stableRow A s i f = 0
    rw [← show g (stableRow A s i) f = stableRow A s i f from
      hu (show i ∈ p ⁻¹' U from hiU)]
    exact (Submodule.mem_dualCoannihilator f).mp hf _
      ⟨stableRow A s i, Submodule.subset_span ⟨i, ⟨hiW, hi.2⟩, rfl⟩, rfl⟩
  exact Filter.mem_comap.mpr ⟨B, ho.mem_nhdsSet.mpr hb,
    (hV.open_subset_closure_inter (ho.preimage hp)).trans
      (closure_minimal hz (isClosed_eq (hc f) continuous_const))⟩

/-- MW II.2.2. Stability on one neighborhood and lifting in every neighborhood. -/
theorem stableGermLaws : StableGermLaws.{u, v, w} := by
  intro A _ s Y _ p C hC hp hc hcut _ g hg D
  have hl := geometricAt_regularNear A p C hC
  constructor
  · filter_upwards [eventually_stable_germ A s p C hg] with δ hd hδ
    exact ⟨hl.le (hg.1 ⟨δ, rfl⟩), hd hδ⟩
  intro V _ hV hSat S hS τ hτ
  obtain ⟨U, hU, hsub⟩ := (mem_nearClasses A p C S).mp hS
  obtain ⟨W, hW, hWU, hs, _⟩ := hcut U hU
  let H := stableSpan A s (p ⁻¹' W ∩ V)
  let M := H.map g
  have hle : M ≤ geometricAt A (regularNear A p C) := LinearMap.map_le_range.trans hg.1
  have : FiniteDimensional ℂ (geometricAt A (regularNear A p C)) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A (regularNear A p C))).mpr
      inferInstance
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hle
  have hτM : τ ∈ M := by
    apply (Subspace.dualCoannihilator_dualAnnihilator_eq (W := M)).le
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    obtain ⟨f', hker, hvan⟩ := stable_rows_detect A s p C hp hc hcut hg hV hW hf
    have hz := (Submodule.mem_dualAnnihilator τ).mp (hl.ge hτ.1) _ hvan
    rw [map_sub, (Submodule.mem_dualAnnihilator τ).mp hτ.2 f' hker, zero_sub,
      neg_eq_zero] at hz
    exact hz
  obtain ⟨δ, hδ, he⟩ := hτM
  have hVspan : H ≤ stableSpan A s V :=
    Submodule.span_mono (Set.image_mono Set.inter_subset_right)
  have hreg : H ≤ regularSpan A V ⊓ regularSpan A (p ⁻¹' U) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨stableRow_mem_regularSpan A s (hSat i hi.2),
      stableRow_mem_regularSpan A s fun j hj => hWU ((hs i j hj).mpr hi.1)⟩
  exact ⟨δ, hVspan hδ, (hreg hδ).1, stableSpan_le_stableDual A s _ hδ,
    hsub (regularSpan_supportedOn A p U (hreg hδ).2), he⟩

end Langlands.Stabilization.Local.Weighted
