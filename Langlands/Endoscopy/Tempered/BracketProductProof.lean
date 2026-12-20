import Langlands.Endoscopy.Tempered.BracketProductStatement

/-! # The conjugation and deep character formulas from quadratic multiplication -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis

universe g y

namespace QuadraticChart

variable {G : Type g} [Group G] [TopologicalSpace G]
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    {e : OpenPartialHomeomorph Y G} {L M Z S J : AddSubgroup Y}
    {b c : Y →+ Y →+ Y} {q : Y →+ Y} {α : AddChar Y ℂˣ}
    (h : QuadraticChart e M S J c)

include h

theorem skew (m n : Y) : c m n = -c n m := by
  have ht := h.alternating (m + n)
  rw [map_add c, AddMonoidHom.add_apply, map_add, map_add, h.alternating, h.alternating,
    zero_add, add_zero] at ht
  exact eq_neg_of_add_eq_zero_left ht

private theorem linearize (hb : ∀ m n, b m n = c m n + c m n)
    (hlm : L ≤ M) (hs : ∀ s ∈ S, ∃ l ∈ L, l + l = s)
    (m : Y) (hm : m ∈ M) (x : Y) (hx : x ∈ L) :
    ∃ y ∈ L, ∃ v ∈ L, e y = e m * e x * (e m)⁻¹ ∧ e v = e y * (e x)⁻¹ ∧
      (∃ l ∈ L, v - (l + l) ∈ Z) ∧ y - (b m x + x) ∈ J ∧ v - b m x ∈ J := by
  obtain ⟨w, hw, hew, hw'⟩ := h.product m hm x (hlm hx)
  have hmx := h.quadratic m hm x (hlm hx)
  have hwS : w - (m + x) ∈ S := by
    convert S.add_mem (h.nested hw') hmx using 1
    abel
  obtain ⟨y, hy, hey, hy'⟩ := h.product w hw (-m) (M.neg_mem hm)
  rw [map_neg, h.skew w m, neg_neg] at hy'
  have hyc := h.cubic m hm _ hwS
  rw [map_sub, map_add, h.alternating, zero_add] at hyc
  have hyJ : y - (b m x + x) ∈ J := by
    rw [hb]
    convert J.add_mem (J.add_mem hw' hy') hyc using 1
    abel
  have hbx : b m x ∈ S := hb m x ▸ S.add_mem hmx hmx
  have hyS : y - x ∈ S := by
    convert S.add_mem (h.nested hyJ) hbx using 1
    abel
  obtain ⟨v, _, hev, hv'⟩ := h.product y hy (-x) (M.neg_mem (hlm hx))
  rw [map_neg, h.skew y x, neg_neg] at hv'
  have hvc := h.cubic x (hlm hx) _ hyS
  rw [map_sub, h.alternating, sub_zero] at hvc
  have hvJ : v - b m x ∈ J := by
    convert J.add_mem (J.add_mem hv' hvc) hyJ using 1
    abel
  have hvS : v ∈ S := by
    exact (sub_add_cancel v (b m x)) ▸ S.add_mem (h.nested hvJ) hbx
  obtain ⟨l, hl, he⟩ := hs v hvS
  obtain ⟨k, hk, he'⟩ := hs _ hyS
  have hyL : y ∈ L := by
    have : y - x ∈ L := he' ▸ L.add_mem hk hk
    simpa using L.add_mem this hx
  rw [hew, h.inverse m hm] at hey
  rw [h.inverse x (hlm hx)] at hev
  exact ⟨y, hyL, v, he ▸ L.add_mem hl hl, hey, hev,
    ⟨l, hl, by rw [he, sub_self]; exact Z.zero_mem⟩, hyJ, hvJ⟩

private theorem compare (hb : ∀ m n, b m n = c m n + c m n)
    (hlm : L ≤ M) (hs : ∀ s ∈ S, ∃ l ∈ L, l + l = s)
    (hd : ∀ m, (∀ x ∈ L, α (b m x) = 1) ↔ m ∈ L ⊔ Z)
    (hj : ∀ j ∈ J, α j = 1)
    (hq : ∀ l ∈ L, q l ∈ L) (hz : ∀ z ∈ Z, q z = 0)
    {x r s : Y} (hx : x ∈ L) (hr : r ∈ L) (ht : s ∈ L)
    (hdeep : ∃ l ∈ L, x - (l + l) ∈ Z)
    (he : e x = e r * e s) (hqr : q r = r) (hqs : q s = 0) (has : α s = 1) :
    α r = α x := by
  obtain ⟨w, hw, hew, hw'⟩ := h.product r (hlm hr) s (hlm ht)
  have hwx : w = x := e.injOn (h.source hw) (h.source (hlm hx)) (hew.trans he.symm)
  subst w
  have herr : x - (r + s) ∈ S := by
    convert S.add_mem (h.nested hw') (h.quadratic r (hlm hr) s (hlm ht)) using 1
    abel
  obtain ⟨k, hk, hek⟩ := hs _ herr
  obtain ⟨l, hl, hd'⟩ := hdeep
  have hxl := hz _ hd'
  rw [map_sub, map_add, sub_eq_zero] at hxl
  have hrk := congrArg q hek
  rw [map_add, map_sub, map_add, hqr, hqs, add_zero, hxl] at hrk
  have hr' : q l - q k + (q l - q k) = r := by
    rw [show q l - q k + (q l - q k) = q l + q l - (q k + q k) by abel, hrk]
    abel
  have hbr : α (c r s) = 1 := by
    have hm : q l - q k ∈ L ⊔ Z :=
      (le_sup_left : L ≤ L ⊔ Z) (L.sub_mem (hq l hl) (hq k hk))
    have hc := (hd _).2 hm s ht
    rw [← hr', map_add, AddMonoidHom.add_apply, ← hb]
    exact hc
  have hxα := hj _ hw'
  rw [AddChar.map_sub_eq_div, div_eq_one, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    has, hbr, mul_one, mul_one] at hxα
  exact hxα.symm

private theorem compactOpen [IsTopologicalGroup G] [IsTopologicalAddGroup Y]
    (a : G) (ho : IsOpen (L : Set Y)) (hc : IsCompact (M : Set Y))
    (hlm : L ≤ M) (hsl : S ≤ L) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      (K : Set G) = (MulAut.conj a) '' (e '' (L : Set Y)) := by
  have hmul : ∀ x ∈ L, ∀ y ∈ L, e x * e y ∈ e '' (L : Set Y) := by
    intro x hx y hy
    obtain ⟨w, _, he, hw⟩ := h.product x (hlm hx) y (hlm hy)
    have ht := L.add_mem (L.add_mem hx hy) (hsl (h.quadratic x (hlm hx) y (hlm hy)))
    exact ⟨w, by simpa using L.add_mem (hsl (h.nested hw)) ht, he⟩
  have h1 : (1 : G) ∈ e '' (L : Set Y) := by
    simpa only [h.inverse 0 M.zero_mem, mul_inv_cancel] using
      hmul 0 L.zero_mem (-0) (L.neg_mem L.zero_mem)
  have he : (L : Set Y) ⊆ e.source := fun _ hx => h.source (hlm hx)
  have hL : IsCompact (L : Set Y) := hc.of_isClosed_subset (L.isClosed_of_isOpen ho) hlm
  let K : OpenSubgroup G := {
    carrier := (MulAut.conj a) '' (e '' (L : Set Y))
    one_mem' := ⟨1, h1, map_one _⟩
    mul_mem' := by
      rintro _ _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, hmul x hx y hy, map_mul _ _ _⟩
    inv_mem' := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(e x)⁻¹, ⟨-x, L.neg_mem hx, h.inverse _ (hlm hx)⟩, map_inv _ _⟩
    isOpen' := (Distribution.conjugationHomeomorph a).isOpenMap _
      (e.isOpen_image_of_subset_source ho he) }
  exact ⟨K, (hL.image_of_continuousOn (e.continuousOn.mono he)).image
    (Distribution.conjugationHomeomorph a).continuous, rfl⟩

end QuadraticChart

/-- Apply quadratic multiplication on the enlarged lattice, then restrict to
the compact open subgroup and compare the two factors of deep elements. -/
theorem bracketProduct : BracketProductStatement.{g,y} := by
  intro G _ _ _ U χ P a Y _ _ _ e L M Z S J b c q α h hb ho hc hhalf hs hd hj hq hz
    hfactor hu hp
  have hlm : L ≤ M := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := hhalf x hx
    exact M.add_mem hm hm
  have hsl : S ≤ L := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := hs x hx
    exact L.add_mem hl hl
  obtain ⟨K, hK, hKe⟩ := h.compactOpen a ho hc hlm hsl
  have hlog : ∀ k ∈ K, ∃ x ∈ L, MulAut.conj a (e x) = k := by
    intro k hk
    change k ∈ (K : Set G) at hk
    rw [hKe] at hk
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hk
    exact ⟨x, hx, rfl⟩
  have hi : ∀ z : G, MulAut.conj a z ∈ K ↔ z ∈ e '' (L : Set Y) := by
    intro z
    change MulAut.conj a z ∈ (K : Set G) ↔ _
    rw [hKe]
    constructor
    · rintro ⟨w, hw, he⟩
      exact (MulAut.conj a).injective he ▸ hw
    · exact fun hz => ⟨z, hz, rfl⟩
  refine ⟨K, hK, ?_, ho, hc, hhalf, ?_, hd, hj, h.inverse, hi, ?_,
    h.linearize hb hlm hs⟩
  · intro k
    obtain ⟨x, hx, he⟩ := hlog _ k.property
    obtain ⟨r, hr, s, ht, hru, hsp, hx'⟩ := hfactor x hx
    refine ⟨⟨_, hru⟩, ⟨_, hsp⟩, (hi _).2 ⟨r, hr, rfl⟩, (hi _).2 ⟨s, ht, rfl⟩, ?_⟩
    rw [← he, hx', map_mul]
    rfl
  · intro m n
    rw [hb, hb, h.skew m n]
    abel
  · intro x hx hdeep u p huk hpk hep
    obtain ⟨r, hr, her⟩ := hlog _ huk
    obtain ⟨s, ht, hes⟩ := hlog _ hpk
    obtain ⟨hqr, hα⟩ := hu r hr u her
    obtain ⟨hqs, has⟩ := hp s ht (show MulAut.conj a (e s) ∈ P by rw [hes]; exact p.property)
    have he : e x = e r * e s := by
      apply (MulAut.conj a).injective
      rw [map_mul, her, hes]
      exact hep.symm
    exact hα.trans (h.compare hb hlm hs hd hj hq hz hx hr ht hdeep he hqr hqs has)

end Langlands.Endoscopy.Tempered
