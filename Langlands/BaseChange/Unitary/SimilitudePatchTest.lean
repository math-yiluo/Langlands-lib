import Langlands.BaseChange.Unitary.SimilitudeFibreRelation
import Langlands.BaseChange.Unitary.SimilitudeOrbitalBoxes

/-! # A test with unit stable sum on a patch -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

variable {S X : Type} [Group S] [Group X] [TopologicalSpace S] [TopologicalSpace X]
  {θ : X →* X} {d : ℕ} {s : S → S → Prop} {R : S → Prop} {g : S}

local notation "C" => twistedCentralizer (MonoidHom.id S) g

/-- The stable classes met by the translated powers of a centralizer neighbourhood. -/
def similitudePatchRegion (s : S → S → Prop) (g : S) (d : ℕ) (V : Set C) : Set S :=
  {h | ∃ a ∈ V, s (a.val ^ d * g) h}

variable {q : S → X → Prop} {r : SimilitudeFibreRepresentatives θ (q g)}

/-- A section of a single rational class in each nearby fibre. -/
def SimilitudeFibrePatch.sectionSet (P : SimilitudeFibrePatch θ d q R g r)
    (V : Set C) (i : Fin r.count) : Set X :=
  (fun a => (P.e i a).val * r.point i) '' V

variable [IsTopologicalGroup X]

private theorem compact_twistedBox (hθ : Continuous θ) {K B : Set X}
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

variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} {m : SimilitudeLocalOrbitalMeasures θ μ}

/-- Values on a fibre are constant. On the specified region they are nonzero
and sum to one over rational classes. Elsewhere they vanish. -/
structure SimilitudePatchValues (m : SimilitudeLocalOrbitalMeasures θ μ) (q : S → X → Prop)
    (D : Set S) (f : X → ℂ) : Prop where
  inside : ∀ h ∈ D, ∃ t : SimilitudeFibreRepresentatives θ (q h),
    (∑ i, m.value f (t.point i)) = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, q h x → m.value f x = c
  outside : ∀ h ∉ D, ∀ x, q h x → m.value f x = 0

set_option maxHeartbeats 600000 in
/-- Give each representative the reciprocal of the number of rational classes. -/
theorem exists_similitudePatchTest (P : SimilitudeFibrePatch θ d q R g r)
    (hp : SimilitudeFibreRelation θ s q) (hm : m.Normalized) (hθ : Continuous θ)
    (hl : HasLargestCompactOpenSubgroup C) (hr : ∃ x, q g x)
    {V : Set C} (hv : IsCompact V) (hne : V.Nonempty)
    (hreg : ∀ a ∈ V, R (a.val ^ d * g))
    (hsep : ∀ a ∈ V, ∀ b ∈ V, s (a.val ^ d * g) (b.val ^ d * g) → a = b)
    {K : Set X} (hk : IsCompact K) (ho : IsOpen K) (hkne : K.Nonempty)
    (hbox : ∀ i, IsOpen (twistedBox θ K (P.sectionSet V i))) :
    ∃ f : SchwartzBruhat X, (∀ x ∈ tsupport f, ∃ h, R h ∧ q h x) ∧
      SimilitudePatchValues m q (similitudePatchRegion s g d V) f := by
  have hstab (i) (x) (hx : x ∈ P.sectionSet V i) :
      twistedCentralizer θ x = twistedCentralizer θ (r.point i) := by
    obtain ⟨a, ha, rfl⟩ := hx
    exact P.stabilizer a (hreg a ha) i
  have hlarge (i) (x) (hx : x ∈ P.sectionSet V i) :
      HasLargestCompactOpenSubgroup (twistedCentralizer θ x) := by
    rw [hstab i x hx]
    let e := (P.e i).symm
    exact hl.of_isClosedEmbedding e.toMonoidHom e.toHomeomorph.isClosedEmbedding
  have hcompact (i) : IsCompact (P.sectionSet V i) :=
    hv.image ((continuous_subtype_val.comp (P.e i).continuous).mul continuous_const)
  have hdis (i j) (x) (hx : x ∈ P.sectionSet V i) (y) (hy : y ∈ P.sectionSet V j)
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
  obtain ⟨f, hf, hval, hz⟩ := exists_similitudeBoxTest hm hθ (fun _ => K) (P.sectionSet V)
    (fun _ => hne.image _) (fun _ => hk) (fun _ => ho) (fun _ => hkne)
    (fun i => compact_twistedBox hθ hk (hcompact i)) hbox hlarge
    (fun i x hx y hy => (hstab i x hx).trans (hstab i y hy).symm) hdis (r.count : ℂ)⁻¹
  refine ⟨f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, z, ⟨a, ha, rfl⟩, k, _, hk'⟩ := Set.mem_iUnion.mp (hf hy)
    exact ⟨_, hreg a ha, hp.invariant (P.member a (hreg a ha) j) ⟨k, trivial, hk'⟩⟩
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

end Langlands.BaseChange.Unitary
