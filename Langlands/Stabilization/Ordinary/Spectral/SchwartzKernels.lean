import Langlands.Stabilization.Ordinary.Spectral.PureLevelKernel
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! Finite-place test functions as separating kernels of finite compact type. -/

noncomputable section

open Set Langlands.HarmonicAnalysis Langlands.Hecke Langlands.FiniteVectors
open scoped Classical CompactlySupported Topology

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

variable {G : Type*} [TopologicalSpace G]

/-- Forget local constancy, retaining the same pointwise values. -/
def schwartz : SchwartzBruhat G →ₗ[ℂ] C_c(G, ℂ) where
  toFun f := ⟨⟨f, f.continuous⟩, f.hasCompactSupport⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem mem (f : SchwartzBruhat G) :
    schwartz f ∈ Submodule.span ℂ (range (schwartz (G := G))) :=
  Submodule.subset_span ⟨f, rfl⟩

private theorem le_range :
    Submodule.span ℂ (range (schwartz (G := G))) ≤ schwartz.range :=
  Submodule.span_le.mpr fun _ h => h

variable [Group G] [IsTopologicalGroup G]

theorem schwartz_translated : KernelAlgebra.Translated (schwartz (G := G)) := by
  intro x f
  refine ⟨_, mem (TestFunction.leftTranslate x f), fun y => ?_⟩
  change f (x⁻¹ * (x * y)) = f y
  rw [inv_mul_cancel_left]

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

omit [Group G] [IsTopologicalGroup G] in
private theorem bump (x : G) {V : Set G} (hV : V ∈ 𝓝 x) :
    ∃ f : SchwartzBruhat G, f x = 1 ∧ ∀ y ∉ V, f y = 0 := by
  obtain ⟨U, hc, ho, hx, hu⟩ := exists_compact_clopen hV
  let one := fun _ : G => (1 : ℂ)
  have hloc : IsLocallyConstant (U.indicator one) :=
    ((LocallyConstant.const G (1 : ℂ)).indicator ho).isLocallyConstant
  exact ⟨⟨_, hloc, HasCompactSupport.intro hc (fun _ h => indicator_of_notMem h one)⟩,
    indicator_of_mem hx one, fun _ h => indicator_of_notMem (mt (@hu _) h) one⟩

omit [IsTopologicalGroup G] in
theorem schwartz_algebra : KernelAlgebra (schwartz (G := G)) where
  at_one := by
    obtain ⟨f, hf, _⟩ := bump (1 : G) (V := univ) Filter.univ_mem
    exact ⟨_, mem f, show f 1 ≠ 0 by rw [hf]; exact one_ne_zero⟩
  separate x y h := by
    obtain ⟨f, hx, hy⟩ := bump x (isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({y} : Set G)ᶜ from h))
    refine ⟨_, mem f, show f x ≠ f y from ?_⟩
    rw [hx, hy y (by simp)]
    exact one_ne_zero
  mul f hf g hg := by
    obtain ⟨a, rfl⟩ := le_range hf
    obtain ⟨b, rfl⟩ := le_range hg
    exact mem ⟨fun x => a x * b x, a.locallyConstant.comp₂ b.locallyConstant (· * ·),
      a.hasCompactSupport.mul_right⟩
  conj f hf := by
    obtain ⟨a, rfl⟩ := le_range hf
    exact mem ⟨fun x => star (a x), a.locallyConstant.comp star,
      a.hasCompactSupport.comp_left (star_zero ℂ)⟩

/-- A compact subgroup may be fixed independently of the test. The orbit map
is locally constant, so even its set of values is finite. -/
theorem schwartz_finite (H : Subgroup G) (hc : IsCompact (H : Set G)) (f : SchwartzBruhat G) :
    IsFiniteVector (left H) (schwartz f : G → ℂ) := by
  obtain ⟨U, _, _, hU⟩ := TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  have hi := (hU f (Finset.mem_singleton_self f)).1
  let : CompactSpace H := isCompact_iff_compactSpace.mp hc
  have hl : IsLocallyConstant (fun k : H => left H k (schwartz f : G → ℂ)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun k => ?_
    have hm : ∀ᶠ l : H in 𝓝 k, l.val⁻¹ * k.val ∈ U :=
      ((continuous_subtype_val.inv.mul continuous_const).continuousAt
        (U.isOpen.mem_nhds (by simp)))
    filter_upwards [hm] with l hl
    funext y
    change f (l.val⁻¹ * y) = f (k.val⁻¹ * y)
    simpa only [mul_assoc, mul_inv_cancel_left] using
      hi ⟨_, hl⟩ (k.val⁻¹ * y)
  exact Module.Finite.iff_fg.mpr (Submodule.fg_span hl.range_finite)

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
