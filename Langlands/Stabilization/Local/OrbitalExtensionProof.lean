import Langlands.Stabilization.Local.OrbitalExtension
import Langlands.Stabilization.Local.AlmostCompactProof
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Gluing orbital classes in the almost compact space -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.OrbitalChart
open HarmonicAnalysis HarishChandraSchwartz Endoscopy.SimultaneousTransfer HeightChart

universe u v w t r

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w} (O : OrbitalChart D ι)

theorem eval_ofCompact (i : ι) (x : O.compact.Q) :
    O.almost.eval i (O.ofCompact x) = O.compact.eval i x := by
  obtain ⟨f, rfl⟩ := O.compact.kernel.mkQ_surjective x
  change O.value i (D.compactCut (point (O.ht i)) f) = O.value i f
  rw [O.atHeight]
  simp [point]

theorem ofCompact_injective : Function.Injective O.ofCompact := by
  intro x y he
  apply (orbitalQuotient O.compact).2
  intro i
  rw [← O.eval_ofCompact, ← O.eval_ofCompact, he]

theorem eval_component (x : O.almost.Q) (y : B) (i : ι) :
    O.compact.eval i (O.component y x) = point y (O.ht i) * O.almost.eval i x := by
  obtain ⟨f, rfl⟩ := O.almost.kernel.mkQ_surjective x
  change O.value i (D.slice y f) = point y (O.ht i) * O.value i (D.slice (O.ht i) f)
  by_cases h : O.ht i = y
  · subst y
    simp [point]
  have hcut : D.compactCut (point y) (D.slice y f) = D.slice y f := by
    apply Subtype.ext
    funext g
    by_cases hg : D.height g = y <;> simp [point, hg]
  rw [← hcut, O.atHeight]
  simp [point, h]

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {A : Type r} [AddCommGroup A] (C : HeightChart G A) (p : B → A)
    (T : SchwartzBruhat G →ₗ[ℂ] O.compact.Q)

/-- The common level on representatives makes the prescribed orbital values
come from a single element of the almost compact quotient. -/
theorem assemble (hlevel : O.UniformLevel T) (f : C.ac) :
    ∃ x : O.almost.Q, ∀ i : ι, O.almost.eval i x =
      O.compact.eval i (T (C.slice (p (O.ht i)) f)) := by
  obtain ⟨K, hK⟩ := C.uniform_cut f
  obtain ⟨L, hL⟩ := hlevel K
  choose F hF he using fun y : B => hL (C.slice (p y) f) (hK (point (p y))).2
  obtain ⟨g, hg, -⟩ := D.glue F ⟨L, hF⟩
  refine ⟨O.almost.classOf g, fun i => ?_⟩
  change O.value i (D.slice (O.ht i) g) = _
  rw [hg, O.atHeight, ← he (O.ht i)]
  change point (O.ht i) (O.ht i) * O.value i (F (O.ht i)) = O.value i (F (O.ht i))
  simp [point]

/-- Slice at the projected height before applying the compact map. -/
def extend (hlevel : O.UniformLevel T) : C.ac →ₗ[ℂ] O.almost.Q where
  toFun f := (O.assemble C p T hlevel f).choose
  map_add' f g := by
    apply (orbitalQuotient O.almost).2
    intro i
    rw [map_add, (O.assemble C p T hlevel _).choose_spec,
      (O.assemble C p T hlevel f).choose_spec, (O.assemble C p T hlevel g).choose_spec]
    simp only [map_add]
  map_smul' c f := by
    apply (orbitalQuotient O.almost).2
    intro i
    rw [RingHom.id_apply, map_smul, (O.assemble C p T hlevel _).choose_spec,
      (O.assemble C p T hlevel f).choose_spec]
    simp only [map_smul]

theorem eval_extend (hlevel : O.UniformLevel T) (f : C.ac) (i : ι) :
    O.almost.eval i (O.extend C p T hlevel f) = O.compact.eval i (T (C.slice (p (O.ht i)) f)) :=
  (O.assemble C p T hlevel f).choose_spec i

theorem extend_spec (hlevel : O.UniformLevel T) (hcut : O.RespectsHeight C p T) :
    O.IsExtension C p T (O.extend C p T hlevel) := by
  constructor
  · intro f
    apply (orbitalQuotient O.almost).2
    intro i
    rw [O.eval_extend, O.eval_ofCompact, C.slice_includeTest, hcut]
    simp [point]
  intro f b g hg i
  have he (a : A) : C.slice a g = b a • C.slice a f := by
    apply Subtype.ext
    change C.cut (point a) g.val = b a • C.cut (point a) f.val
    rw [hg, C.cut_point]
  rw [O.eval_extend, O.eval_extend, he, map_smul, map_smul, smul_eq_mul]

theorem extension_unique (hlevel : O.UniformLevel T) (U : C.ac →ₗ[ℂ] O.almost.Q)
    (hU : O.IsExtension C p T U) : U = O.extend C p T hlevel := by
  apply LinearMap.ext
  intro f
  apply (orbitalQuotient O.almost).2
  intro i
  let a := p (O.ht i)
  have he := hU.2 f (point a) (C.includeTest (C.slice a f)) rfl i
  rw [hU.1, O.eval_ofCompact] at he
  rw [O.eval_extend]
  simpa [point, a] using he.symm

theorem orbitalExtension : OrbitalExtensionStatement.{u,v,w,t,r} := by
  intro M _ _ _ _ _ _ B _ D ι O
  refine ⟨O.ofCompact_injective, O.eval_component, ?_⟩
  intro G _ _ _ _ _ _ A _ C p T hlevel hcut
  exact ⟨O.extend C p T hlevel, O.extend_spec C p T hlevel hcut,
    O.extension_unique C p T hlevel⟩

end Langlands.Stabilization.Local.OrbitalChart
