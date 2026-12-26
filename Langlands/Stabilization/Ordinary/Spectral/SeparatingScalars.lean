import Langlands.Stabilization.Ordinary.Spectral.ScalarLocalization
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Compactness.Lindelof

/-! Separation on a conull parameterized set of spectral labels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open MeasureTheory Set Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.ScalarLocalization

variable {X T : Type*} [m : MeasurableSpace X] [AddCommGroup T] [Module ℂ T]
    {μ : Measure X} {V : X → T →ₗ[ℂ] ℂ}

/-- Conditions on one real multiplier on the given transform space. -/
structure Scalar (μ : Measure X) (V : X → T →ₗ[ℂ] ℂ) where
  value : X → ℝ
  measurable : Measurable value
  bounded : ∃ R : ℝ, ∀ᵐ x ∂μ, |value x| ≤ R
  acts : Acts μ V value

namespace Scalar

def regions (μ : Measure X) (V : X → T →ₗ[ℂ] ℂ) : Set (Set X) :=
  {s | MeasurableSet s ∧ ∃ a : Scalar μ V, ∀ᵐ x ∂μ, x ∈ s ↔ 0 < a.value x}

private def constant (r : ℝ) : Scalar μ V where
  value _ := r
  measurable := measurable_const
  bounded := ⟨|r|, ae_of_all _ fun _ => le_rfl⟩
  acts := Acts.const r

def shift (a : Scalar μ V) (t : ℝ) : Scalar μ V where
  value x := a.value x - t
  measurable := a.measurable.sub measurable_const
  bounded := by
    obtain ⟨R, hR⟩ := a.bounded
    refine ⟨R + |t|, ?_⟩
    filter_upwards [hR] with x hx using (abs_sub _ _).trans (add_le_add_left hx _)
  acts := by simpa only [sub_eq_add_neg] using a.acts.add (Acts.const (-t))

theorem measurable_generated (a : Scalar μ V) :
    Measurable[MeasurableSpace.generateFrom (regions μ V)] a.value := by
  apply measurable_of_Ioi
  intro t
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨a.measurable measurableSet_Ioi, a.shift t, ae_of_all _ fun x => by
      change t < a.value x ↔ 0 < a.value x - t
      exact sub_pos.symm⟩

/-- The generating class includes every measurable null modification
of a positive set. Hence separation need hold only on the conull carrier. -/
theorem generate [StandardBorelSpace X] {ι : Type*} [Countable ι] (a : ι → Scalar μ V)
    {s : Set X} (hs : MeasurableSet s) (hc : ∀ᵐ x ∂μ, x ∈ s)
    (sep : InjOn (fun x i => (a i).value x) s) :
    m = MeasurableSpace.generateFrom (regions μ V) := by
  let q (x : X) (i : ι) := (a i).value x
  have hq : Measurable q := measurable_pi_iff.mpr fun i => (a i).measurable
  have tuple (r : MeasurableSpace X) (h : ∀ i, Measurable[r] fun x => q x i) :
      Measurable[r] q := measurable_pi_iff.mpr h
  have hq' := tuple (MeasurableSpace.generateFrom (regions μ V))
    (fun i => (a i).measurable_generated)
  have hcarrier : MeasurableSet[MeasurableSpace.generateFrom (regions μ V)] s := by
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨hs, constant 1, ?_⟩
    filter_upwards [hc] with x hx
    simp [hx, constant]
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun u hu => hu.1)
  intro u hu
  have hnull : MeasurableSet[MeasurableSpace.generateFrom (regions μ V)] (u \ s) := by
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨hu.diff hs, constant 0, ?_⟩
    filter_upwards [hc] with x hx
    simp [hx, constant]
  have hi : MeasurableSet (q '' (u ∩ s)) :=
    (hu.inter hs).image_of_measurable_injOn hq (sep.mono inter_subset_right)
  have he : u = (s ∩ q ⁻¹' (q '' (u ∩ s))) ∪ (u \ s) := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ s
      · exact Or.inl ⟨h, x, ⟨hx, h⟩, rfl⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, y, ⟨hy, hy'⟩, hxy⟩ | ⟨hx, _⟩)
      · exact sep hy' hx hxy ▸ hy
      · exact hx
  rw [he]
  exact (hcarrier.inter (hq' hi)).union hnull

end Scalar

variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {s : Set X} {p : Y → X}

/-- Continuity is required after pullback to the parameter space only.
Different parameters may give the same label. -/
structure Separation (μ : Measure X) (V : X → T →ₗ[ℂ] ℂ) (s : Set X) (p : Y → X) : Prop where
  measurable : MeasurableSet s
  conull : ∀ᵐ x ∂μ, x ∈ s
  cover : s ⊆ Set.range p
  detect : ∀ x ∈ s, ∃ f, Continuous (fun y => V (p y) f) ∧ V x f ≠ 0
  distinguish : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    ∃ a : Scalar μ V, Continuous (a.value ∘ p) ∧ a.value x ≠ a.value y

namespace Separation

variable (H : Separation μ V s p)

include H in
theorem detecting : ∃ f : ℕ → T, ∀ᵐ x ∂μ, ∃ i, V x (f i) ≠ 0 := by
  let O (f : T) := interior {y | V (p y) f ≠ 0}
  have hc : p ⁻¹' s ⊆ ⋃ f, O f := by
    intro y hy
    obtain ⟨f, h, hn⟩ := H.detect (p y) hy
    exact mem_iUnion.mpr ⟨f, mem_interior_iff_mem_nhds.mpr
      ((isOpen_ne_fun h continuous_const).mem_nhds hn)⟩
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof _).indexed_countable_subcover
    O (fun _ => isOpen_interior) hc
  refine ⟨f, ?_⟩
  filter_upwards [H.conull] with x hx
  obtain ⟨y, rfl⟩ := H.cover hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hf (show y ∈ p ⁻¹' s from hx))
  exact ⟨i, interior_subset hi⟩

include H in
theorem separating :
    ∃ r : Set (Scalar μ V), r.Countable ∧ InjOn (fun x (a : r) => a.val.value x) s := by
  let R := {z : Y × Y | p z.1 ∈ s ∧ p z.2 ∈ s ∧ p z.1 ≠ p z.2}
  let O (a : Scalar μ V) := interior {z : Y × Y | a.value (p z.1) ≠ a.value (p z.2)}
  have hc : R ⊆ ⋃ a, O a := by
    rintro ⟨y,z⟩ ⟨hy,hz,hn⟩
    obtain ⟨a, ha, he⟩ := H.distinguish _ hy _ hz hn
    exact mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr
      ((isOpen_ne_fun (ha.comp continuous_fst) (ha.comp continuous_snd)).mem_nhds he)⟩
  obtain ⟨r, hr, hcov⟩ := (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover
    O (fun _ => isOpen_interior) hc
  refine ⟨r, hr, ?_⟩
  intro x hx y hy he
  obtain ⟨b,rfl⟩ := H.cover hx
  obtain ⟨c,rfl⟩ := H.cover hy
  by_contra hn
  obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp (hcov (show (b,c) ∈ R from ⟨hx,hy,hn⟩))
  exact (interior_subset h) (congrFun he ⟨a,ha⟩)

include H in
theorem generate [StandardBorelSpace X] :
    m = MeasurableSpace.generateFrom (Scalar.regions μ V) := by
  obtain ⟨r, hr, hs⟩ := H.separating
  have := hr.to_subtype
  exact Scalar.generate (fun a : r => a.val) H.measurable H.conull hs

def generators [StandardBorelSpace X] : Generators μ V where
  sets := Scalar.regions μ V
  generate := H.generate
  positive := by
    rintro t ⟨_, a, ha⟩
    obtain ⟨R,hR⟩ := a.bounded
    exact ⟨a.value, R, a.acts, hR, ha⟩
  tests := H.detecting.choose
  detect := H.detecting.choose_spec

end Separation
end Langlands.Stabilization.Ordinary.Spectral.ScalarLocalization
