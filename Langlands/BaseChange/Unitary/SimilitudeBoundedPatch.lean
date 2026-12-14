import Langlands.BaseChange.Unitary.SimilitudePatchWindow

/-! # Shrinking stable sections inside compact sets -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Filter
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

variable {S X : Type} [Group S] [Group X] [TopologicalSpace S] [TopologicalSpace X]
  {θ : X →* X} {d : ℕ} {s : S → S → Prop} {R : S → Prop} {g : S}
  {q : S → X → Prop} {r : SimilitudeFibreRepresentatives θ (q g)}

local notation "C" => twistedCentralizer (MonoidHom.id S) g

/-- The compact bound on tests obtained from a single set of conjugators
and a fixed section. The section may subsequently be shrunk. -/
def SimilitudeFibrePatch.bound (P : SimilitudeFibrePatch θ d q R g r)
    (K : Set X) (V : Set C) : Set X :=
  ⋃ i, twistedBox θ K (P.sectionSet V i)

section Tests
variable [IsTopologicalGroup X]

private theorem compact_box (hθ : Continuous θ) {K B : Set X}
    (hk : IsCompact K) (hb : IsCompact B) : IsCompact (twistedBox θ K B) := by
  let f (z : X × X) := twistedConj θ z.2 z.1
  have hf : Continuous f := (continuous_snd.inv.mul continuous_fst).mul (hθ.comp continuous_snd)
  have he : twistedBox θ K B = f '' (B ×ˢ K) := by
    ext x
    constructor
    · rintro ⟨b, hb', a, ha, he⟩
      exact ⟨(b, a), ⟨hb', ha⟩, he⟩
    · rintro ⟨⟨b, a⟩, ⟨hb', ha⟩, he⟩
      exact ⟨b, hb', a, ha, he⟩
  rw [he]
  exact (hb.prod hk).image hf


theorem SimilitudeFibrePatch.compact_bound (P : SimilitudeFibrePatch θ d q R g r)
    (hθ : Continuous θ) {K : Set X} {V : Set C} (hk : IsCompact K) (hv : IsCompact V) :
    IsCompact (P.bound K V) :=
  isCompact_iUnion fun i => compact_box hθ hk
    (hv.image ((continuous_subtype_val.comp (P.e i).continuous).mul continuous_const))

variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} {m : SimilitudeLocalOrbitalMeasures θ μ}

/-- The box construction of `exists_similitudePatchTest` with its support
bound and section coordinates retained. -/
theorem SimilitudeFibrePatch.boundedTest [IsTopologicalGroup S] (P : SimilitudeFibrePatch θ d q R g r)
    (hp : SimilitudeFibreRelation θ s q) (hm : m.Normalized) (hθ : Continuous θ)
    (hl : HasLargestCompactOpenSubgroup C) (hr : ∃ x, q g x)
    (A : SimilitudePatchWindow s R g d) {K : Set X} (hk : IsCompact K) (ho : IsOpen K)
    (hkne : K.Nonempty) (hopen : ∀ h, R h → ∀ x, q h x → SimilitudeConjugationOpen θ x) :
    ∃ f : SchwartzBruhat X, tsupport f ⊆ P.bound K A.V ∧
      (∀ x ∈ tsupport f, ∃ a ∈ A.V, q (a.val ^ d * g) x) ∧
      SimilitudePatchValues m q (similitudePatchRegion s g d A.V) f := by
  have hreg := A.regular
  have hsep := A.separate
  have hv := A.compact
  have hne : A.V.Nonempty := ⟨1, A.one⟩
  have hbox := P.isOpen_box A.isOpen hreg ho hopen
  have hstab (i) (x) (hx : x ∈ P.sectionSet A.V i) :
      twistedCentralizer θ x = twistedCentralizer θ (r.point i) := by
    obtain ⟨a, ha, rfl⟩ := hx
    exact P.stabilizer a (hreg a ha) i
  have hlarge (i) (x) (hx : x ∈ P.sectionSet A.V i) :
      HasLargestCompactOpenSubgroup (twistedCentralizer θ x) := by
    rw [hstab i x hx]
    let e := (P.e i).symm
    exact hl.of_isClosedEmbedding e.toMonoidHom e.toHomeomorph.isClosedEmbedding
  have hcompact (i) : IsCompact (P.sectionSet A.V i) :=
    hv.image ((continuous_subtype_val.comp (P.e i).continuous).mul continuous_const)
  have hdis (i j) (x) (hx : x ∈ P.sectionSet A.V i) (y) (hy : y ∈ P.sectionSet A.V j)
      (h : IsTwistedConjugate ⊤ θ x y) : i = j ∧ x = y := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    obtain rfl := hsep a ha b hb (hp.unique (hp.invariant (P.member a (hreg a ha) i) h)
      (P.member b (hreg b hb) j))
    obtain rfl := P.distinct a (hreg a ha) i j h
    exact ⟨rfl, rfl⟩
  obtain ⟨x, hx⟩ := hr
  obtain ⟨i, _⟩ := r.covers x hx
  have hn : (r.count : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  obtain ⟨f, hf, hval, hz⟩ := exists_similitudeBoxTest hm hθ (fun _ => K) (P.sectionSet A.V)
    (fun _ => hne.image _) (fun _ => hk) (fun _ => ho) (fun _ => hkne)
    (fun i => compact_box hθ hk (hcompact i)) hbox hlarge
    (fun i x hx y hy => (hstab i x hx).trans (hstab i y hy).symm) hdis (r.count : ℂ)⁻¹
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, z, ⟨a, ha, rfl⟩, k, _, hk'⟩ := Set.mem_iUnion.mp (hf hy)
    exact ⟨a, ha, hp.invariant (P.member a (hreg a ha) j) ⟨k, trivial, hk'⟩⟩
  · rintro h ⟨a, ha, hah⟩
    rw [← hp.same hah]
    obtain ⟨t, ht, ht'⟩ := P.representatives a (hreg a ha)
    have he (y) (hy : q (a.val ^ d * g) y) : m.value f y = (r.count : ℂ)⁻¹ := by
      obtain ⟨j, hj⟩ := t.covers y hy
      obtain ⟨k, hk'⟩ := ht' j
      exact hval k (t.point j) ⟨a, ha, hk'.symm⟩ y hj
    refine ⟨t, ?_, _, inv_ne_zero hn, he⟩
    simp only [fun j => he _ (t.mem_fibre j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ht, nsmul_eq_mul, mul_inv_cancel₀ hn]
  · intro h hh y hy
    apply hz
    rintro j z ⟨a, ha, rfl⟩ hzy
    exact hh ⟨a, ha, hp.unique (hp.invariant (P.member a (hreg a ha) j) hzy) hy⟩

end Tests

theorem SimilitudeFibrePatch.bound_mono (P : SimilitudeFibrePatch θ d q R g r)
    (K : Set X) {V V' : Set C} (h : V ⊆ V') : P.bound K V ⊆ P.bound K V' := by
  intro x hx
  obtain ⟨i, z, ⟨a, ha, rfl⟩, k, hk, he⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i, _, ⟨a, h ha, rfl⟩, k, hk, he⟩

section Separation
omit [TopologicalSpace X]
variable [T2Space S] (A : SimilitudePatchWindow s R g d)

include A in
/-- The parameters in the section belonging to any specified fibre form a
subsingleton. Near one, meeting any of finitely many fibres forces the same
fibre to occur at one. -/
theorem SimilitudePatchWindow.eventually_central (hp : SimilitudeFibreRelation θ s q)
    {T : Set X} (ht : T.Finite) :
    ∀ᶠ a : C in 𝓝 1, ∀ x ∈ T, q (a.val ^ d * g) x → q g x := by
  induction T, ht using Set.Finite.induction_on with
  | empty => simp
  | @insert x T _ _ ih =>
    have he : ∀ᶠ a : C in 𝓝 1, q (a.val ^ d * g) x → q g x := by
      by_cases h : q g x
      · exact Eventually.of_forall (fun _ _ => h)
      let Z := {a : C | a ∈ A.V ∧ q (a.val ^ d * g) x}
      have hz : Z.Subsingleton := fun a ha b hb => A.separate a ha.1 b hb.1 (hp.unique ha.2 hb.2)
      have hone : (1 : C) ∉ Z := fun h1 => h (by simpa using h1.2)
      filter_upwards [A.isOpen.mem_nhds A.one, hz.isClosed.isOpen_compl.mem_nhds hone]
        with a ha hna hx using (hna ⟨ha, hx⟩).elim
    filter_upwards [he, ih] with a ha ha' y hy
    rcases hy with rfl | hy
    · exact ha
    · exact ha' y hy

/-- Simultaneous restriction for both kinds of fibre, preserving openness of
power images and the regularity of all section points. -/
theorem SimilitudePatchWindow.shrink [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
    (hpow : SimilitudePowerOpen C d)
    (hs : SimilitudeFibreRelation (MonoidHom.id S) s s) (hq : SimilitudeFibreRelation θ s q)
    {T : Set S} {T' : Set X} (ht : T.Finite) (ht' : T'.Finite) :
    ∃ B : SimilitudePatchWindow s R g d, B.V ⊆ A.V ∧ IsOpen ((fun a => a ^ d) '' B.V) ∧
      (∀ a ∈ B.V, ∀ y ∈ T, s (a.val ^ d * g) y → s g y) ∧
      (∀ a ∈ B.V, ∀ x ∈ T', q (a.val ^ d * g) x → q g x) := by
  obtain ⟨U, hu, h1, _, ho⟩ := hpow
  have hN := inter_mem (A.isOpen.mem_nhds A.one) (inter_mem (hu.mem_nhds h1)
    ((A.eventually_central hs ht).and (A.eventually_central hq ht')))
  obtain ⟨V, hV, hvo, hvc, hv⟩ := Langlands.Topology.hasCompactOpenNeighborhoodBasis_of_mathlib
    (1 : C) _ hN
  exact ⟨⟨V, hV, hvc, hvo, fun a ha => A.regular a (hv ha).1,
      fun a ha b hb => A.separate a (hv ha).1 b (hv hb).1⟩,
    fun _ ha => (hv ha).1, ho V (fun _ ha => (hv ha).2.1) hvo,
    fun _ ha => (hv ha).2.2.1, fun _ ha => (hv ha).2.2.2⟩

end Separation

end Langlands.BaseChange.Unitary
