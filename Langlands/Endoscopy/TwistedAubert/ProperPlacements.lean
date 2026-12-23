import Langlands.Endoscopy.TwistedAubert.WholeFlag
import Langlands.Endoscopy.TwistedAubert.ColumnPullback

/-! # Fixed comparisons indexed by nonempty placements -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric Aubert.ActualCutComplex
universe u v w
variable {n r : ℕ} {P : PairSizes n r} {s : Cuts n}

namespace PairSizes

/-- A placement with no outside row pairs defines the empty cut. -/
theorem cuts_zero (P : PairSizes n r) (x : Placement r 0) : P.cuts x = ∅ := by
  simp [cuts,reflect]

theorem positive_of_nonempty (hne : s.Nonempty) (x : P.AtCut s) :
    ∃ m, m < r ∧ ∃ a : Placement r (m+1), P.cuts a = s := by
  obtain ⟨⟨⟨m,hm⟩,a⟩,ha⟩ := x
  cases m with
  | zero => exact (hne.ne_empty (ha.symm.trans (P.cuts_zero a))).elim
  | succ m => exact ⟨m,by omega,a,ha⟩

end PairSizes

namespace GLComplex.Columns
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
  {Y : GLComplex.{u,v} D n} (L : Y.Columns) {σ : Equiv.Perm (Fin L.shape.length)}
  (pairs : ColumnOrbits L.shape σ P)

/-- Exchange of support quotients on proper stable cuts, prior to any comparison
of their fixed parts. -/
def ProperExchange : Prop :=
  ∀ s : Cuts n, s.Nonempty → ∀ hs : reflect s = s, ∃ O : SupportOrder D L.shape
    (Aubert.ActualCutComplex.shape s),
    SupportExchange (L.support O) (Y.stableValue hs) (pairs.partner O.index hs)

/-- Compare the induced fixed pieces only at cuts coming from a positive number
of occupied outside row pairs. -/
def PlacementComparisons : Prop :=
  ∀ (m : ℕ), m < r → ∀ (a : Placement r (m+1))
    (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape (P.cuts a)))
    (H : SupportExchange (L.support O) (Y.stableValue (P.stable a))
      (pairs.partner O.index (P.stable a))), FixedPieces H.domains O.index

set_option maxHeartbeats 1000000 in
theorem fixed_of_placements (h : L.PlacementComparisons pairs)
    (hne : s.Nonempty) (hs : reflect s = s)
    (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s))
    (H : SupportExchange (L.support O) (Y.stableValue hs) (pairs.partner O.index hs)) :
    FixedPieces H.domains O.index := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  by_cases hx : Nonempty (P.AtCut s)
  · obtain ⟨m,hm,a,rfl⟩ := PairSizes.positive_of_nonempty hne hx.some
    exact h m hm a O H
  intro i hi
  exfalso
  apply hx
  refine ⟨pairs.fixedStandard s hs pairs.coordinates pairs.coordinates_block
    ⟨⟨O.index i.val,hi⟩,?_⟩⟩
  have he : pairs.partner O.index hs i.val = i.val := i.property
  have hcos := pairs.partner_coset O.index hs i.val
  rw [he] at hcos
  exact hcos

theorem proper_of_placements (hex : L.ProperExchange pairs) (h : L.PlacementComparisons pairs) :
    L.ProperEvaluations pairs := by
  intro s hne hs
  obtain ⟨O,H⟩ := hex s hne hs
  exact ⟨O,⟨H.domains,rfl,L.fixed_of_placements pairs h hne hs O H⟩⟩

def weylData_of_placements (hn : 0 < n) (hex : L.ProperExchange pairs)
    (h : L.PlacementComparisons pairs) : L.WeylData r :=
  L.weylData_of_proper pairs hn (L.proper_of_placements pairs hex h)

theorem no_pairs {P₀ : PairSizes n 0} (pairs₀ : ColumnOrbits L.shape σ P₀) :
    L.PlacementComparisons pairs₀ := fun _ hm => (Nat.not_lt_zero _ hm).elim

variable {Z : GLComplex.{u,v} E.canonicalTopologicalData n} (M : Z.Columns)
  {τ : Equiv.Perm (Fin M.shape.length)} (q : ColumnOrbits M.shape τ P)
  {K : Type w} [Field K] [Algebra K E.Carrier] (c : E.Carrier ≃ₐ[K] E.Carrier)
  (hc : c * c = 1) (hcont : letI := E.canonicalTopologicalData.topology; Continuous c)
  (hn : 0 < n) (hp : letI := E.canonicalTopologicalData.topology; Z.θ.toMulEquiv = glTwist c n hc)
  {N : Subgroup (GeneralLinear n E.Carrier)} {χ : N →* ℂˣ} (hw : Z.FixesFunctional N χ)

include hcont hn hp hw in
theorem properExchange_of_paired (ho : q.OutsideIn) (ht : q.t ≤ 1) (h : M.PairedBy c hc τ) :
    M.ProperExchange q := by
  intro s _ hs
  obtain ⟨O⟩ := SupportOrder.exists_order E.canonicalTopologicalData M.shape
    (Aubert.ActualCutComplex.shape s) hn
  exact ⟨O,M.exchange_of_paired c hc hcont q hn hp hw ho ht h O hs⟩

include hcont hn hp hw in
theorem weylData_single_column {P₀ : PairSizes n 0} (q₀ : ColumnOrbits M.shape τ P₀)
    (ht : q₀.t ≤ 1) (h : M.PairedBy c hc τ) : Nonempty (M.WeylData 0) := by
  have ho : q₀.OutsideIn := fun i => Fin.elim0 i
  exact ⟨M.weylData_of_placements q₀ hn
    (M.properExchange_of_paired q₀ c hc hcont hn hp hw ho ht h) (M.no_pairs q₀)⟩

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
