import Langlands.Endoscopy.ECR.DerivativeInduction

/-! # Infinitesimal length and the rank changes in sign induction -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter Packet
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}

namespace SignOccurrence
variable (X : SignOccurrence.{u,v,w,i,l,g,r,o} R S)

/-- Length of the standard infinitesimal Weil representation with multiplicities. -/
def infLength : ℕ := (X.param.blocks.bind R.classes).card

theorem infLength_eq : X.infLength = 2 * (X.param.bad.bind R.classes).card +
    ∑ j, X.length j := by
  have hbad : (X.param.bad.map C.dualConj).bind R.classes =
      (X.param.bad.bind R.classes).map s.conjugateDual := by
    rw [Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr X.blocks.classes_paired
  have hgood : (Finset.univ.val.map X.param.block).bind R.classes =
      ∑ j, (X.blocks.weights j).classes := by
    rw [Multiset.bind_map]
    simp only [X.blocks.classes_good]
    rfl
  have hw (j : X.param.I) : (X.blocks.weights j).classes.card = X.length j := by
    simp [WeightString.classes, Multiset.card_sum, length]
  simp only [infLength, Parameter.blocks, Catalog.expand, Multiset.add_bind, hbad, hgood,
    Multiset.card_add, Multiset.card_map, Multiset.card_sum, hw]
  omega

theorem infLength_weight : X.infLength = X.data.weight := by
  rw [X.infLength_eq, SignData.weight, X.rows, Multiset.map_map]
  rfl

variable {X} {Y : SignOccurrence.{u,v,w,i,l,g,r,o} R S}
    {keep : Finset X.param.I} {a : X.param.I → ℕ}

theorem Retains.infLength (h : X.Retains Y keep a) : Y.infLength = ∑ j ∈ keep, a j := by
  rw [Y.infLength_weight, SignData.weight, h.rows, Y.paired_zero h.1, mul_zero, zero_add,
    Multiset.map_map]
  rfl

/-- The two infinitesimal lengths consist of two copies of the respective
rank and a common residual length. -/
def CommonCore (X Y : SignOccurrence R S) (rank : ∀ G, S.Irr G → ℕ) : Prop :=
  ∃ n, X.infLength = 2 * X.repRank rank + n ∧ Y.infLength = 2 * Y.repRank rank + n
open Langlands.VirtualRepresentation.Weil

/-- A decomposition into a general linear support, its conjugate dual,
and the residual infinitesimal support. -/
def SplitsAt (X : SignOccurrence R S) (rank : ∀ G, S.Irr G → ℕ)
    (W : Multiset (IrreducibleBasis.{l,0} (weilSubgroup F E))) : Prop :=
  ∃ U : Multiset (IrreducibleBasis.{l,0} (weilSubgroup F E)), U.card = X.repRank rank ∧ X.param.blocks.bind R.classes = U + U.map s.conjugateDual + W

theorem SplitsAt.length_eq {rank : ∀ G, S.Irr G → ℕ} {W} (hx : X.SplitsAt rank W) :
    X.infLength = 2 * X.repRank rank + W.card := by
  obtain ⟨U,hu,he⟩ := hx
  rw [infLength,he,Multiset.card_add,Multiset.card_add,Multiset.card_map,hu,two_mul]

theorem CommonCore.of_splits {rank : ∀ G, S.Irr G → ℕ} {W}
    (hx : X.SplitsAt rank W) (hy : Y.SplitsAt rank W) : X.CommonCore Y rank :=
  ⟨W.card,hx.length_eq,hy.length_eq⟩


namespace CommonCore
variable {rank : ∀ G, S.Irr G → ℕ} (h : X.CommonCore Y rank)
include h

theorem rank_eq {n : ℕ} (he : X.infLength = 2 * n + Y.infLength) :
    X.repRank rank = n + Y.repRank rank := by
  obtain ⟨_,hx,hy⟩ := h
  omega

theorem paired (hr : X.Retains Y Finset.univ X.length) :
    X.repRank rank = (X.param.bad.bind R.classes).card + Y.repRank rank := by
  apply h.rank_eq
  rw [X.infLength_eq, hr.infLength]

theorem repeated {j k : X.param.I} (hr : X.Retains Y ((Finset.univ.erase j).erase k) X.length)
    (hb : X.param.bad = 0) (hne : j ≠ k) (he : X.param.block j = X.param.block k) :
    X.repRank rank = X.length j + Y.repRank rank := by
  apply h.rank_eq
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have hl : X.length j = X.length k := congrArg C.arthurDim he
  rw [X.infLength_eq, hr.infLength, hb, Multiset.zero_bind, Multiset.card_zero,
    ← Finset.add_sum_erase _ X.length (Finset.mem_univ j), ← Finset.add_sum_erase _ X.length hk]
  omega

theorem remove {j : X.param.I} (hr : X.Retains Y (Finset.univ.erase j) X.length)
    (hb : X.param.bad = 0) (hl : X.length j = 2) : X.repRank rank = 1 + Y.repRank rank := by
  apply h.rank_eq
  rw [X.infLength_eq, hr.infLength, hb, Multiset.zero_bind, Multiset.card_zero,
    ← Finset.add_sum_erase _ X.length (Finset.mem_univ j)]
  omega

theorem lower {j : X.param.I} (hr : X.Retains Y Finset.univ (X.lower j))
    (hb : X.param.bad = 0) (hl : 2 < X.length j) : X.repRank rank = 1 + Y.repRank rank := by
  apply h.rank_eq
  have hs : ∑ k ∈ Finset.univ.erase j, X.lower j k = ∑ k ∈ Finset.univ.erase j, X.length k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
  rw [X.infLength_eq, hr.infLength, hb, Multiset.zero_bind, Multiset.card_zero,
    ← Finset.add_sum_erase _ X.length (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (X.lower j) (Finset.mem_univ j), hs,
    show X.lower j j = X.length j - 2 from Function.update_self _ _ _]
  omega

end CommonCore
end SignOccurrence
end Langlands.Endoscopy.ECR
