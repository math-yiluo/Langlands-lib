import Langlands.Endoscopy.CoTempered.StarLinearSegment
import Langlands.Representation.Derivative.Iteration

/-! # Reading a segment head on a subgroup of a two-block Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.General GeneralLinear MixedProductTensor PadicField.TopologicalData
universe u r

namespace StarLinearSegment
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
    {n : ℕ}

/-- A strong segment head, allowing a change of the expression for its degree. -/
structure Head (S : letI := T.topology
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier)) (m : ℕ) where
  seg : Segment.{r,u} T
  rank : seg.rank = m
  degree : n = seg.degree
  head : letI := T.topology
    T.IsSegmentHead seg ((Derivative.generalLinearRankCast T degree).obj S)

variable {T}

/-- The radical is a standard two-block radical. Its normalizing subgroup acts
through the block Levi, with the indicated tensor action on `W`. -/
def Split (Δ : Segment.{r,u} T) (d : n = Δ.degree) :
    ∀ (_U M : Subgroup (GeneralLinear n F.Carrier)), Rep.{max u r} ℂ M → Prop := by
  subst n
  let := T.topology
  exact fun U M W => ∃ (q : ℕ) (hq : 0 < q) (hl : q < Δ.length),
    let B := Δ.splitShape q hq hl
    U = B.unipotentSubgroup F.Carrier ∧
    ∃ (hM : M ≤ B.leviSubgroup F.Carrier)
      (X : SmoothRep.{0,u,max u r} ℂ (GeneralLinear (Δ.terminal q hl).degree F.Carrier))
      (Y : SmoothRep.{0,u,max u r} ℂ (GeneralLinear (Δ.initial q hq).degree F.Carrier)),
      T.IsSegmentHead (Δ.terminal q hl) X ∧ T.IsSegmentHead (Δ.initial q hq) Y ∧
      Nonempty (Representation.Equiv ((external X.representation Y.representation).comp
        ((coordinates Δ q hq hl).comp (Subgroup.inclusion hM))) W.ρ)

/-- Include the case of a trivial radical, needed at length one. -/
def Head.Action {m : ℕ} {S : letI := T.topology
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier)} (H : Head T S m)
    (U M : Subgroup (GeneralLinear n F.Carrier)) (W : Rep.{max u r} ℂ M) : Prop :=
  letI := T.topology
  (U = ⊥ ∧ Nonempty (Representation.Equiv (S.representation.comp M.subtype) W.ρ)) ∨ Split H.seg H.degree U M W

end StarLinearSegment

/-- Nondivisible cuts vanish, and either description of a linear endpoint
coefficient identifies the Jacquet module on the specified normalizing subgroup. -/
def StarHeadRestrictionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData),
    letI := T.topology
    ∀ {n m : ℕ} (S : SmoothRep.{0,u,max u r} ℂ (GeneralLinear n F.Carrier))
      (H : StarLinearSegment.Head.{u,r} T S m),
    S.IsIrreducible ∧
    (∀ (k : ℕ) (hk : 0 < k) (hn : k < n), ¬ m ∣ k →
      Subsingleton (Jacquet.Coinvariants S.representation
        ((BlockShape.ofPair (n-k) k (Nat.sub_pos_of_lt hn) hk
          (Nat.sub_add_cancel hn.le)).unipotentSubgroup F.Carrier))) ∧
    ∀ (U M : Subgroup (GeneralLinear n F.Carrier)) (hc : IsClosed (U : Set (GeneralLinear n F.Carrier)))
      (hn : M ≤ Subgroup.normalizer (U : Set (GeneralLinear n F.Carrier))) (W : Rep.{max u r} ℂ M),
      letI := T.generalLinearLocallyCompactSpace n
      letI := T.generalLinearNonarchimedean n
      H.Action U M W → Nonempty (((normalizedJacquetFunctor U M hc hn).obj S).representation.Equiv W.ρ)

end Langlands.Endoscopy.CoTempered
