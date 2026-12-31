import Langlands.Stabilization.Global.SimpleTransport
import Langlands.Endoscopy.Classical.TitsUnitaryRangeProof
import Langlands.Endoscopy.Classical.TitsEvenRangeProof

/-! # Composition of relative maps on a simple coordinate -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy Langlands.Endoscopy.ClassicalTits
open Langlands.Endoscopy.EvenOrthogonal (Cuts StandardFlag)
open Langlands.Endoscopy.SplitBC (Family size)

namespace Langlands.Stabilization.Global
universe u v

namespace SimpleTransport

section Paired
variable {b : Family} {n : ℕ} {c d e : Cuts n} {x x' : Signed (size b n)} {y y' : Signed n}

private theorem paired_comp (h : Unitary.Paired b y x) (k : Unitary.Paired b y' x') :
    Unitary.Paired b (y'.comp y) (x'.comp x) := by
  refine ⟨fun _ i => by simp [Signed.comp, h.1 rfl, k.1 rfl], ?_, ?_⟩
  · intro j
    exact (congrArg x'.perm (h.2.1 j)).trans (k.2.1 _)
  · intro i
    simp only [Signed.comp, Equiv.trans_apply, h.2.2 i]
    by_cases hi : y.flip i = true <;> by_cases he : y'.flip (y.perm i) = true <;>
      simp [k.2.1, k.2.2, hi, he]

private theorem Match.paired (h : Match b c d x y) : Unitary.Paired b y x := by
  obtain ⟨B,⟨u,hu,hp⟩,hy⟩ := h
  exact ((BC.rangeStatement b n c d).2.1 B).unique hu hy ▸ hp

private theorem Match.comp (h : Match b c d x y) (k : Match b d e x' y') :
    Match b c e (x'.comp x) (y'.comp y) := by
  have hp := paired_comp h.paired k.paired
  obtain ⟨B,_,hu⟩ := h
  obtain ⟨D,_,hv⟩ := k
  have hr := ((BC.rangeStatement b n c d).2.2 B y hu).comp
    ((BC.rangeStatement b n d e).2.2 D y' hv)
  obtain ⟨A,hA,_⟩ := (BC.rangeStatement b n c e).1 _ hr
  exact ⟨A,⟨_,hA,hp⟩,hA⟩

end Paired

open ClassicalTits.Even.Chart (reflect turn_eq corresponds_iff cancel)

private theorem assoc {n} (a b c : Signed n) : (a.comp b).comp c = a.comp (b.comp c) := by
  ext i <;> simp [Signed.comp]

private theorem reflect_add {n} (z w : ZMod 2) :
    (reflect n w).comp (reflect n z) = reflect n (z+w) := by
  ext i
  · rfl
  · by_cases hi : i.val + 1 = n
    · simp only [Signed.comp, reflect, Equiv.refl_apply, hi, true_and]
      revert z w
      decide
    · simp [Signed.comp, reflect, hi]

private theorem commutes {n} {c d : Cuts n} {B : BlockMap c d} {a : Signed n}
    (h : BC.Corresponds B a) {z : ZMod 2} (hz : z ≠ 0 → c.last < n) :
    (reflect n z).comp a = a.comp (reflect n z) := by
  ext i
  · rfl
  · have bit : ((a.perm i).val + 1 = n ∧ z ≠ 0) ↔ (i.val + 1 = n ∧ z ≠ 0) := by
      constructor
      · rintro ⟨he,hn⟩
        have := hz hn
        have hfix := (h.2.2 (a.perm i) (by omega)).1
        exact ⟨(a.perm.injective hfix) ▸ he, hn⟩
      · rintro ⟨he,hn⟩
        have := hz hn
        exact ⟨by rw [(h.2.2 i (by omega)).1, he],hn⟩
    simp only [Signed.comp, reflect, Equiv.refl_apply, bit]
    exact Bool.xor_comm _ _

section D
variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
  {m : ℕ} {δ : Fˣ} {s t q : StandardFlag m δ} {r : K}
  {x x' : Signed (size .sp (m+1))} {z z' : ZMod 2} {y y' : Signed (m+1)}

private def chart (r : K) (s t : StandardFlag m δ) (y : Signed (m+1)) : Signed (m+1) :=
  (Even.turn t r).comp (y.comp (Even.turn s r))

private theorem chart_comp (r : K) (s t q : StandardFlag m δ) (y y' : Signed (m+1)) :
    chart r s q (y'.comp y) = (chart r t q y').comp (chart r s t y) := by
  simp only [chart, turn_eq, assoc]
  congr 1
  rw [← assoc (reflect _ _) (reflect _ _)]
  ext i <;> simp [Signed.comp, reflect]

private theorem MatchD.split (h : MatchD r s t x z y) :
    ∃ a, Match .sp (Even.chartCuts s) (Even.chartCuts t) x a ∧
      (z ≠ 0 → (Even.chartCuts s).last < m+1) ∧ chart r s t y = a.comp (reflect _ z) := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨_, ⟨B,hB,(corresponds_iff h.2.1).mp h⟩, h.2.1, (cancel _ _).symm⟩

private theorem MatchD.comp (h : MatchD r s t x z y) (k : MatchD r t q x' z' y') :
    MatchD r s q (x'.comp x) (z + z') (y'.comp y) := by
  obtain ⟨a,ha,hz,he⟩ := h.split
  obtain ⟨a',ha',hz',he'⟩ := k.split
  obtain ⟨D,hD,hc⟩ := ha.comp ha'
  obtain ⟨B,_,hb⟩ := ha
  have hz'' : z' ≠ 0 → (Even.chartCuts s).last < m+1 := by rw [hb.1]; exact hz'
  have Hadd : z + z' ≠ 0 → (Even.chartCuts s).last < m+1 := by
    by_cases h0 : z = 0
    · simpa [h0] using hz''
    · exact fun _ => hz h0
  refine ⟨D,hD,(corresponds_iff Hadd).mpr ?_⟩
  change BC.Corresponds D ((chart r s q (y'.comp y)).comp (reflect _ (z + z')))
  have e : chart r s q (y'.comp y) = (a'.comp a).comp (reflect _ (z + z')) := by
    rw [chart_comp r s t q, he, he', assoc, ← assoc (reflect _ z') a,
        commutes hb hz'', assoc a, reflect_add, assoc]
  rw [e,cancel]
  exact hc

end D
end SimpleTransport

open SimpleTransport

theorem simpleTransport : SimpleTransportStatement.{u,v} := by
  constructor
  · intro b k n c d
    obtain ⟨ux,ub,ur⟩ := Unitary.rangeStatement b n c d
    obtain ⟨cy,cb,cr⟩ := BC.rangeStatement k n c d
    refine ⟨?_,?_,?_,fun _ _ _ _ _ h h' => h.comp h'⟩
    · intro x hx
      obtain ⟨B,hB,hunique⟩ := ux x hx
      obtain ⟨y,hy,hu⟩ := cb B
      refine ⟨y, ⟨B,hB,hy⟩, ?_⟩
      rintro y' ⟨B',hB',hy'⟩
      exact hu y' (hunique B' hB' ▸ hy')
    · intro y hy
      obtain ⟨B,hB,hunique⟩ := cy y hy
      obtain ⟨x,hx,hu⟩ := ub B
      refine ⟨x, ⟨B,hx,hB⟩, ?_⟩
      rintro x' ⟨B',hx',hB'⟩
      exact hu x' (hunique B' hB' ▸ hx')
    · rintro x y ⟨B,hx,hy⟩
      exact ⟨ur B x hx, cr B y hy⟩
  · intro F _ _ K _ _ _ m δ r hr s t
    obtain ⟨ux,ub,ur⟩ := Unitary.rangeStatement .sp (m+1) (Even.chartCuts s) (Even.chartCuts t)
    obtain ⟨dy,db,dr⟩ := Even.rangeStatement F K m δ r hr s t
    refine ⟨?_,?_,?_,fun _ _ _ _ _ _ _ h h' => h.comp h'⟩
    · intro x hx z hz
      obtain ⟨B,hB,hunique⟩ := ux x hx
      obtain ⟨a,ha,hp⟩ := hB
      obtain ⟨y,hy,hu⟩ := db B z ha.1 hz
      refine ⟨y, ⟨B,⟨a,ha,hp⟩,hy⟩, ?_⟩
      rintro y' ⟨B',hB',hy'⟩
      exact hu y' (hunique B' hB' ▸ hy')
    · intro y hy
      obtain ⟨⟨B,z⟩,hB,hunique⟩ := dy y hy
      obtain ⟨x,hx,hu⟩ := ub B
      refine ⟨⟨x,z⟩, ⟨B,hx,hB⟩, ?_⟩
      rintro ⟨x',z'⟩ ⟨B',hx',hB'⟩
      have eq := hunique (B',z') hB'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact Prod.ext (hu _ hx') rfl
    · rintro x z y ⟨B,hB,hy⟩
      have hx := ur B x hB
      have hd := dr B z y hy
      refine ⟨hx,hy.2.1,hd.1,?_⟩
      intro B' hB'
      rw [(ux x hx).unique hB' hB]
      exact hd.2

end Langlands.Stabilization.Global
