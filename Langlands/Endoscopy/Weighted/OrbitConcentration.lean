import Langlands.Endoscopy.Weighted.PointDetection
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Detection on a union of orbits carrying the induction integral -/

noncomputable section
open Filter Topology MeasureTheory MulAction Set
open Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.Weighted
open OrbitalGerm
universe u v s r o
variable {B : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {q : B.Index → Y}
  {O : OrbitalSpace B q}

namespace OrbitalGerm.OrbitalSpace

/-- A presentation by an absolutely convergent integral with almost all
parameters mapping into `V`. The measure and density include the Haar
normalization in the given test quotient. -/
def Concentrated (O : OrbitalSpace B q) (τ : Dist B) (V : Set O.X) : Prop :=
  ∃ (T : Type r) (_ : MeasurableSpace T) (μ : Measure T) (z : T → O.X) (w : T → ℂ),
    (∀ᵐ t ∂μ, z t ∈ V) ∧ ∀ f : SchwartzBruhat O.X,
      Integrable (fun t => f (z t) * w t) μ ∧ τ (O.test f) = ∫ t, f (z t) * w t ∂μ

theorem sigmaCompact_part {V : Set O.X} (y : Y) (sub : V ⊆ O.π ⁻¹' {y})
    (inv : ∀ (g : O.G) x, x ∈ V → g • x ∈ V) : IsSigmaCompact V := by
  let p := Quotient.mk (orbitRel O.G O.X)
  have fin : (p '' V).Finite := (O.finite y).subset (image_mono sub)
  have eq : V = ⋃ i ∈ p '' V, orbit O.G i.out := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion₂.mpr ⟨p x, ⟨x, hx, rfl⟩, mem_orbit_symm.mp
        (Quotient.mk_out (s := orbitRel O.G O.X) x)⟩
    · intro hx
      obtain ⟨_, ⟨z, hz, rfl⟩, hx'⟩ := mem_iUnion₂.mp hx
      obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hx'
      obtain ⟨k, hk⟩ := mem_orbit_iff.mp (show (p z).out ∈ orbit O.G z from
        Quotient.mk_out (s := orbitRel O.G O.X) z)
      exact inv g _ (hk ▸ inv k z hz)
  rw [eq]
  exact isSigmaCompact_biUnion fin.countable fun i _ =>
    isSigmaCompact_range (continuous_id.smul (continuous_const (y := i.out)))

private theorem separate {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {V W : Set X}
    (hv : IsSigmaCompact V) (hw : IsSigmaCompact W) (hd : Disjoint V W) :
    ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧
      (∀ x ∈ V, ∀ᶠ n in atTop, x ∈ U n) ∧ (∀ x ∈ W, ∀ᶠ n in atTop, x ∉ U n) := by
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp hv
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp hw
  have ex (n : ℕ) : ∃ U : Set X, IsClopen U ∧
      Subtype.val '' compactCovering V n ⊆ U ∧ U ⊆ (Subtype.val '' compactCovering W n)ᶜ := by
    apply SchwartzBruhat.exists_isClopen_between
      ((isCompact_compactCovering V n).image continuous_subtype_val)
      ((isCompact_compactCovering W n).image continuous_subtype_val).isClosed.isOpen_compl
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
    exact disjoint_left.mp hd x.property (h ▸ y.property)
  choose U hc hV hW using ex
  refine ⟨U, hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : V)
    exact (eventually_ge_atTop n).mono fun m hm => hV m ⟨_, compactCovering_subset V hm hn, rfl⟩
  · intro x hx
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : W)
    exact (eventually_ge_atTop n).mono fun m hm h =>
      hW m h ⟨_, compactCovering_subset W hm hn, rfl⟩

theorem cut_sequence {V : Set O.X} (y : Y) (sub : V ⊆ O.π ⁻¹' {y})
    (inv : ∀ (g : O.G) x, g • x ∈ V ↔ x ∈ V) (f : SchwartzBruhat O.X) :
    ∃ a : ℕ → SchwartzBruhat O.X, (∀ n x, ‖a n x‖ ≤ ‖f x‖) ∧
      (∀ x ∈ V, ∀ᶠ n in atTop, a n x = f x) ∧
      (∀ x, O.π x = y → x ∉ V → ∀ᶠ n in atTop, a n x = 0) := by
  have hv := sigmaCompact_part y sub fun g x => (inv g x).mpr
  have hw : IsSigmaCompact ((O.π ⁻¹' {y}) \ V) := by
    refine sigmaCompact_part y sdiff_subset fun g x hx => ⟨?_, mt (inv g x).mp hx.2⟩
    exact (O.invariant g x).trans hx.1
  obtain ⟨U, hc, hi, ho⟩ := separate hv hw disjoint_sdiff_right
  refine ⟨fun n => SchwartzBruhat.cutoff (hc n) f, ?_, ?_, ?_⟩
  · intro n x
    rw [SchwartzBruhat.cutoff_apply]
    by_cases hx : x ∈ U n
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  · exact fun x hx => (hi x hx).mono fun _ hn => indicator_of_mem hn _
  · exact fun x hx hx' => (ho x ⟨hx, hx'⟩).mono fun _ hn => indicator_of_notMem hn _

private theorem integral_limit {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (z : T → O.X) (w : T → ℂ)
    (hi : ∀ f : SchwartzBruhat O.X, Integrable (fun t => f (z t) * w t) μ)
    {a : ℕ → SchwartzBruhat O.X} {f g : SchwartzBruhat O.X}
    (bd : ∀ n x, ‖a n x‖ ≤ ‖f x‖)
    (ev : ∀ᵐ t ∂μ, ∀ᶠ n in atTop, a n (z t) = g (z t)) :
    Tendsto (fun n => ∫ t, a n (z t) * w t ∂μ) atTop (𝓝 (∫ t, g (z t) * w t ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => ‖f (z t) * w t‖)
    (fun n => (hi (a n)).aestronglyMeasurable) (hi f).norm ?_ ?_
  · intro n
    refine ae_of_all μ fun t => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (bd n _) (norm_nonneg _)
  · filter_upwards [ev] with t ht
    exact tendsto_const_nhds.congr' (ht.mono fun _ hn => congrArg (· * w t) hn.symm)

theorem Concentrated.tendsto {τ : Dist B} {V : Set O.X} (h : O.Concentrated.{u,v,s,r} τ V)
    {a : ℕ → SchwartzBruhat O.X} {f : SchwartzBruhat O.X}
    (bd : ∀ n x, ‖a n x‖ ≤ ‖f x‖) (ev : ∀ x ∈ V, ∀ᶠ n in atTop, a n x = f x) :
    Tendsto (fun n => τ (O.test (a n))) atTop (𝓝 (τ (O.test f))) := by
  obtain ⟨T, m, μ, z, w, hv, hμ⟩ := h
  simp only [fun g => (hμ g).2]
  exact integral_limit μ z w (fun g => (hμ g).1) bd (hv.mono fun t ht => ev _ ht)

namespace PointMeasures
variable (M : O.PointMeasures)

theorem tendsto_at_orbit (i : O.Relevant) {a : ℕ → SchwartzBruhat O.X}
    {f g : SchwartzBruhat O.X} (bd : ∀ n x, ‖a n x‖ ≤ ‖f x‖)
    (ev : ∀ k : O.G, ∀ᶠ n in atTop, a n (k • i.val) = g (k • i.val)) :
    Tendsto (fun n => M.value i (O.test (a n))) atTop (𝓝 (M.value i (O.test g))) := by
  have eq (x : SchwartzBruhat O.X) : M.value i (O.test x) = (M.measure i).value x :=
    M.represents i x
  simp only [eq, OrbitMeasure.value]
  let L := M.measure i
  exact tendsto_const_nhds.mul (integral_limit L.ν (fun q => (L.e q.out)⁻¹ • i.val)
    (fun q => (O.ω (L.e q.out) : ℂ)) (fun f => (M.descends i f).1) bd
    (ae_of_all L.ν fun _ => ev _))

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

/-- If an induced integral is carried by selected orbits, only those
point formulas are required, even in the presence of boundary orbits. -/
theorem span_of_concentrated (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    {τ : Dist B} {y : Y} (hg : τ ∈ geometricAt B (classFilter q y))
    {V : Set O.X} (sub : V ⊆ O.π ⁻¹' {y}) (inv : ∀ (g : O.G) x, g • x ∈ V ↔ x ∈ V)
    (h : O.Concentrated.{u,v,s,r} τ V)
    {U : Set (Dist B)} (sel : ∀ i : O.Relevant, i.val ∈ V → M.value i ∈ U) :
    τ ∈ Submodule.span ℂ (M.selected y U) := by
  apply (M.mem_span_selected_iff y U τ).mpr
  intro f hf
  obtain ⟨a, bd, hv, hw⟩ := cut_sequence y sub inv f
  refine tendsto_nhds_unique (h.tendsto bd hv) ?_
  have hall : O.HasValues y (M.selected y Set.univ) := by
    intro x hx hω
    let i : O.Relevant := ⟨x, hω⟩
    refine ⟨M.measure i, M.descends i, fun η hη => ⟨i, ⟨hx, trivial⟩, ?_⟩⟩
    exact ((M.measure i).existsUnique_represents (M.descends i)).unique (M.represents i) hη
  have hm := O.geometricAt_le_span (valueCoverage B Y q O hu y _ hall) hg
  clear hg h
  induction hm using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hη
    by_cases hV : i.val ∈ V
    · have ht := M.tendsto_at_orbit i (g := f) bd (fun k => hv _ ((inv k _).mpr hV))
      rwa [M.represents i, hf i hi (sel i hV)] at ht
    · have ht := M.tendsto_at_orbit i (g := 0) bd
        (fun k => hw _ ((O.invariant k _).trans hi) (mt (inv k _).mp hV))
      simpa only [map_zero] using ht
  | zero => exact tendsto_const_nhds
  | add τ η _ _ hτ hη => simpa only [LinearMap.add_apply, add_zero] using hτ.add hη
  | smul k τ _ hτ => simpa only [LinearMap.smul_apply, smul_zero] using hτ.const_smul k

end PointMeasures
end OrbitalGerm.OrbitalSpace

namespace Unramified.ConstantTermRows
variable {A : Tests.{u,v}} {C : Type o} [TopologicalSpace C] [TopologicalSpace A.Index]
  {p : A.Index → C} (N : ConstantTermRows p q)

theorem detected_of_concentrated [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (M : O.PointMeasures) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    {x : C} {γ : Dist A} (hg : γ ∈ geometricAt A (classFilter p x))
    {V : Set O.X} (sub : V ⊆ O.π ⁻¹' {N.classes x}) (inv : ∀ (g : O.G) z, g • z ∈ V ↔ z ∈ V)
    (h : O.Concentrated.{u,v,s,r} (N.induce γ) V)
    {U : Set (Dist B)} (sel : ∀ i : O.Relevant, i.val ∈ V → M.value i ∈ U) :
    N.Detected M x γ U :=
  (N.detected_iff M x γ U).mpr
    (M.span_of_concentrated hu (N.localize x hg) sub inv h sel)

end Unramified.ConstantTermRows
end Langlands.Endoscopy.Weighted
