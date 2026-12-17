import Langlands.Covering.KazhdanPatterson.KPCompactCoefficientComparison

/-! # Levi sums on fixed compact supports and varying sets of places -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open Filter Global KPLeviClass
open scoped Classical
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty}
local notation "Places" => Finset (KTheory.NumberFieldPlace K)

namespace KPTraceCoverData

/-- Contributions indexed by sets of places with a common compact constraint on
both class sums. The coefficients and orbital weights may all vary. -/
structure LeviSeries (C : KPTraceCoverData hζ r c) where
  B : BlockShape r
  a : Places → KPLeviClass B K → ℂ
  b : Places → KPLeviClass B K → ℂ
  I : Places → KPLeviClass B K → ℂ
  W : Places → C.datum.cocycle.Extension → ℂ
  Ω : Set (AdelicGL K r)
  compact : IsCompact Ω
  descent : ∀ᶠ S : Places in atTop, Nonempty (C.CoefficientDescent B S (a S) (b S))
  covariance : ∀ᶠ S : Places in atTop, C.LeviOrbitalWeight B (W S)
  support : ∀ᶠ S : Places in atTop,
    (∀ t, a S t * I S t ≠ 0 → power B n t ∈ ambientSupport B Ω) ∧
    (∀ t, b S t * C.leviClassValue B (W S) t ≠ 0 → t ∈ ambientSupport B Ω)

namespace LeviSeries
variable {C : KPTraceCoverData hζ r c} (T : C.LeviSeries)

def linear (S : Places) : ℂ := ∑' t, T.a S t * T.I S t

def covered (S : Places) : ℂ := ∑' t, T.b S t * C.leviClassValue T.B (T.W S) t

/-- The exponent counts the blocks of the group whose trace formula is used. -/
def Matches (k : ℕ) : Prop :=
  ∀ᶠ S : Places in atTop, ∀ x : T.B.Levi K, KPPrimaryLevi T.B x →
    T.a S (KPLeviClass.mk T.B x) ≠ 0 →
    (∑' u : Fin T.B.length → rootsOfUnity n K, T.I S (KPLeviClass.mk T.B (translate T.B x u))) =
      (n : ℂ) ^ k * T.W S (C.rationalLift (T.B.leviEmbedding K (x ^ n)))

theorem matches_of_split (i : Fin T.B.length)
    (hs : ∀ᶠ S : Places in atTop, ∀ x : T.B.Levi K, KPPrimaryLevi T.B x →
      T.a S (KPLeviClass.mk T.B x) ≠ 0 → HasSplitMatch n x (T.I S)
        (T.W S (C.rationalLift (T.B.leviEmbedding K (x ^ n))))) : T.Matches 1 := by
  filter_upwards [hs] with S h x hx ha
  rw [pow_one]
  exact (h x hx ha).sum_translates hζ i

theorem summable : ∀ᶠ S : Places in atTop,
    Summable (fun t => T.a S t * T.I S t) ∧
    Summable (fun t => T.b S t * C.leviClassValue T.B (T.W S) t) := by
  have hf := finite_ambientSupport T.B T.compact
  filter_upwards [T.support] with S hs
  exact ⟨summable_of_hasFiniteSupport ((finite_preimage_power T.B n hf).subset (fun _ => hs.1 _)),
    summable_of_hasFiniteSupport (hf.subset (fun _ => hs.2 _))⟩

/-- Compact support upgrades pointwise eventual comparison to a comparison of sums.
The coefficient identity is used only over the common compact constraint. -/
theorem comparison (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) {k : ℕ} (hm : T.Matches k)
    (hc : EventualComparison T.B n T.a T.b) :
    ∀ᶠ S : Places in atTop, T.linear S = (n : ℂ) ^ k * T.covered S := by
  filter_upwards [T.descent, T.covariance, T.support, T.summable, hm,
    hc.on_compact T.compact] with S hD hw hs hf he ha
  obtain ⟨D⟩ := hD
  have hg : HasSum (fun t => (n : ℂ) ^ k * (T.b S t * C.leviClassValue T.B (T.W S) t))
      (T.linear S) := by
    apply C.hasSum_primaryLevi_of_power T.B hr h1 _ _ hf.1.hasSum
    · exact fun _ h => (D.support (left_ne_zero_of_mul h)).primary T.B S
    · intro y hy
      have h := right_ne_zero_of_mul hy
      rw [hw.classValue_mk T.B C y] at h
      exact ⟨(D.support_cover (left_ne_zero_of_mul h)).primary T.B S,
        hw.good T.B C y (right_ne_zero_of_mul h)⟩
    · intro x hx
      change (∑' u : Fin T.B.length → rootsOfUnity n K,
        T.a S (KPLeviClass.mk T.B (translate T.B x u)) * T.I S (KPLeviClass.mk T.B (translate T.B x u))) = _
      by_cases h : KPLeviClass.mk T.B (x ^ n) ∈ ambientSupport T.B T.Ω
      · simp only [D.linear_translate h1 hx, tsum_mul_left, hw.classValue_mk T.B C,
          ← ha x hx h]
        by_cases hx' : T.a S (KPLeviClass.mk T.B x) = 0
        · simp [hx']
        rw [he x hx hx', MonoidHom.comp_apply, mul_left_comm]
      · have hb := not_imp_comm.mp (hs.2 _) h
        rw [hb, mul_zero]
        refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
        intro u
        by_contra hne
        have ht := hs.1 _ hne
        change KPLeviClass.mk T.B (translate T.B x u ^ n) ∈ ambientSupport T.B T.Ω at ht
        rw [translate_pow] at ht
        exact h ht
  exact hg.tsum_eq.symm.trans tsum_mul_left

end LeviSeries
end KPTraceCoverData

variable [CompactSpace (AdeleQuotient K)] {V : Finset (Global.FinitePlace K)}
local notation "Word" => List ({v // v ∉ V} × Fin (r+2) × Bool)

/-- For each word, the two geometric expansions and their weights may depend on
the set of places. There is no common threshold requirement across words. -/
theorem KPGenuineBlockIdentity.of_leviSeries (C : KPTraceCoverData hζ (r+1) c)
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    {a : ℂ} {L T : Word → ℂ} {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (b : ι → ℂ) (d : κ → ℂ) (G : ι → Word → ℂ) (H : κ → Word → ℂ)
    (hg : ∀ i ∈ s, KPLeviTraceTerm (KPGenuineBlockSystem hζ c) V r (G i))
    (hh : ∀ j ∈ t, KPBlockWordExpansion (KPGenuineBlockSystem hζ c) V r (H j))
    (m : Word → ℕ) (w : ∀ l, Places → Fin (m l) → ℂ) (D : ∀ l, Fin (m l) → C.LeviSeries)
    (hm : ∀ l i, (D l i).Matches 1)
    (hc : ∀ l i, EventualComparison (D l i).B n (D l i).a (D l i).b)
    (hL : ∀ l, ∀ᶠ S in atTop, L l + ∑ j ∈ t, d j * H j l = ∑ k, w l S k * (D l k).linear S)
    (hT : ∀ l, ∀ᶠ S in atTop, T l + ∑ i ∈ s, b i * G i l = (a * n) * ∑ k, w l S k * (D l k).covered S) :
    KPGenuineBlockIdentity hζ c V r a L T := by
  refine KPGenuineBlockIdentity.of_levi s t b d G H hg hh fun l => ?_
  have he := eventually_all.mpr fun i => (D l i).comparison (by omega) h1 (hm l i) (hc l i)
  obtain ⟨S,hL',hT',hs⟩ := ((hL l).and ((hT l).and he)).exists
  rw [hL', hT', mul_assoc, Finset.mul_sum (a := (n : ℂ))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs, pow_one, mul_left_comm]

end Langlands.KazhdanPatterson
