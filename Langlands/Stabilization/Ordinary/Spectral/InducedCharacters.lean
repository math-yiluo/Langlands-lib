import Langlands.Stabilization.Ordinary.Spectral.ConstituentTransfer
import Langlands.Stabilization.Ordinary.Spectral.KernelDetection

/-! Extracting an individual induction column from the character identity on tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 95000

open Set MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral

namespace OrbitMeasure.Transfer

open LeviInputs.Level

universe v w
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
    {N : S.Levi} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : OrbitMeasure.{v} P N X} {T : OrbitMeasure.{w} P N Y}
    (C : T.Constituents) (D : R.Transfer T)

/-- The two row expansions agree on the selected tests. On the Levi
side the character is evaluated on the entire induced multiset. -/
structure Matching (tests : Set (Y → ℂ)) : Prop where
  target : ∀ a : R.Sources, (Function.support (D.factor (R.inducedLabel a))).Finite
  source : ∀ a : R.Sources, (Function.support (D.discrete a.1.1.val a.2)).Finite
  rows : ∀ a : R.Sources, ∀ f ∈ tests, D.row f (R.inducedLabel a) =
    ∑' j, D.discrete a.1.1.val a.2 j * ((C.parts a.1.1.property.le j a.1.2).map f).sum

variable [DecidableEq Y]

omit [MeasurableSpace Y] in
private theorem one_value (s : Multiset Y) (f : Y → ℂ) (π : Y)
    (h : ∀ y ∈ s, y ≠ π → f y = 0) :
    (s.map f).sum = (s.count π : ℂ) * f π := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons y s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih (fun z hz => h z (by simp [hz]))]
    by_cases he : π = y
    · subst y
      rw [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Multiset.count_cons_of_ne he, h y (by simp) (Ne.symm he), zero_add]

private theorem copy_sum {J : Type*} (m : J → ℕ) (d : J → ℂ)
    (hd : (Function.support d).Finite) :
    (∑' b : Σ j, Fin (m j), d b.1) = ∑' j, d j * (m j : ℂ) := by
  have hs : Summable (fun b : Σ j, Fin (m j) => d b.1) := by
    apply Summable.of_norm
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
      ⟨fun j => (hasSum_fintype _).summable, ?_⟩
    refine summable_of_ne_finset_zero (s := hd.toFinset) fun j hj => ?_
    have hz : d j = 0 := by simpa [Function.mem_support] using hj
    simp [hz]
  rw [hs.tsum_sigma]
  refine tsum_congr fun j => ?_
  change (∑' _ : Fin (m j), d j) = _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem Matching.induces {C : T.Constituents} {D : R.Transfer T} {tests : Set (Y → ℂ)}
    (h : D.Matching C tests) (π : Y)
    (sep : ∀ s : Finset Y, ∃ f ∈ tests, f π ≠ 0 ∧ ∀ y ∈ s, y ≠ π → f y = 0) :
    D.Induces C π := by
  intro a
  let d := D.discrete a.1.1.val a.2
  let s (j) := C.parts a.1.1.property.le j a.1.2
  let u := (h.target a).toFinset
  let t := (h.source a).toFinset
  obtain ⟨f,hf,hπ,hz⟩ := sep (u ∪ t.biUnion fun j => (s j).toFinset)
  have he := h.rows a f hf
  unfold row at he
  rw [tsum_eq_single π] at he
  · apply mul_right_cancel₀ hπ
    rw [he, copy_sum (fun j => (s j).count π) d (h.source a), ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    change d j * ((s j).map f).sum = d j * _ * _
    by_cases hj : d j = 0
    · rw [hj, zero_mul, zero_mul, zero_mul]
    have ht : j ∈ t := (Set.Finite.mem_toFinset _).mpr hj
    rw [one_value (s j) f π (fun y hy => hz y (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j,ht,Multiset.mem_toFinset.mpr hy⟩))), mul_assoc]
  · intro y hy
    by_cases hdy : D.factor (R.inducedLabel a) y = 0
    · rw [hdy, zero_mul]
    have hu : y ∈ u := (Set.Finite.mem_toFinset _).mpr hdy
    rw [hz y (Finset.mem_union_left _ hu) hy, mul_zero]

end OrbitMeasure.Transfer

namespace UnitaryExpansion

open LeviInputs.Level
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

universe w u v r d
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,v} L Q t)
    {ι : Type*} (K : ι → LevelKernel (E.ops.measures S.ambient))

def products : Set (L.Rep S.ambient → ℂ) :=
  {f | ∃ i b, E.transform ((K i).test b) = f}

theorem separate_products (π : L.Rep S.ambient)
    (hπ : ∃ i, π.val.integratedLinear (E.ops.measures S.ambient).dg (K i).kernel ≠ 0)
    (s : Finset (L.Rep S.ambient)) :
    ∃ f ∈ E.products K, f π ≠ 0 ∧ ∀ y ∈ s, y ≠ π → f y = 0 := by
  obtain ⟨i,hi⟩ := hπ
  let C := (K i).compression
  obtain ⟨g,hg⟩ := C.visible_of_full π ((K i).dimension_pos π hi) ((K i).full π)
  obtain ⟨f,hf⟩ := (K i).interpolate (insert π s) (Pi.single π (C.restrict π g))
  obtain ⟨b,hb⟩ := E.same_transform K i f
  refine ⟨E.transform f.val, ⟨i,b,hb.symm⟩, ?_, ?_⟩
  · have he : C.restrict π f = C.restrict π g :=
      (hf π (Finset.mem_insert_self _ _)).trans (Pi.single_eq_same _ _)
    have ho : C.matrices.op π f = C.matrices.op π g :=
      congrArg (LinearMap.toMatrix (C.basis π).toBasis (C.basis π).toBasis) he
    have ht : C.matrices.tr π f = E.transform f.val π :=
      C.ordinary π (E.ops.traceable S.ambient π) f
    rw [← ht]
    change Matrix.trace (C.matrices.op π f) ≠ 0
    rw [ho]
    exact hg
  · intro y hy hn
    have he : C.restrict y f = 0 :=
      (hf y (Finset.mem_insert_of_mem hy)).trans (Pi.single_eq_of_ne hn _)
    have ho : C.matrices.op y f = 0 := by
      apply LinearMap.mem_ker.mp
      rw [C.kernel]
      exact LinearMap.mem_ker.mpr he
    have ht : C.matrices.tr y f = E.transform f.val y :=
      C.ordinary y (E.ops.traceable S.ambient y) f
    rw [← ht]
    change Matrix.trace (C.matrices.op y f) = 0
    rw [ho, Matrix.trace_zero]

variable {X : Type*} [MeasurableSpace X]
    {R : OrbitMeasure.{r} E.families S.ambient X}
    {T : OrbitMeasure.{d} E.families S.ambient (L.Rep S.ambient)}
    (C : T.Constituents) (D : R.Transfer T)

theorem column_of_products (H : KernelAlgebra (fun i => (K i).kernel))
    (h : D.Matching C (E.products K)) (w : R.Sources → ℂ) (π : L.Rep S.ambient)
    (ha : D.Absolute C w π) :
    D.column (R.stableProper w) π = C.proper (D.onLevi w) π := by
  have := (E.ops.measures S.ambient).lc
  exact D.column_proper C w π
    (h.induces π (E.separate_products K π (H.detects (E.ops.measures S.ambient).dg π.val))) ha

end UnitaryExpansion
end Langlands.Stabilization.Ordinary.Spectral
