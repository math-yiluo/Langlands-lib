import Langlands.Endoscopy.Weighted.RegularExclusion
import Langlands.Endoscopy.Weighted.CompactLieDescent

/-! # From compact descent and support exclusion to the regular identity -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open CentralProjection ValuativeRel

universe t u v w a b i j k x y z e l r

variable {E : Type t} [Field E] [ValuativeRel E] {U : ModelField E} {p : ℕ}

namespace CompactLieData

variable (A B : CompactLieData.{t,u,v,w,a,b,i,j,k} U p)
  (q : A.X.twisted.inducedElliptic) (s : B.X.twisted.inducedElliptic)

/-- Identify the inner parameters of a lift with those at its occurrence
as a group in its own right. Compare the ordinary Lie evaluations before
stable subtraction. -/
structure InnerLink where
  levis : A.X.Epsilon q.val ≃ B.X.Epsilon s.val
  determinant : ∀ L, A.X.dJ q.val L = B.X.dJ s.val (levis L)
  index : ∀ L, (A.X.twisted.induced q.val).relIndex (A.C.Z q.val L ⊓ A.X.twisted.M') =
    (B.X.twisted.induced s.val).relIndex (B.C.Z s.val (levis L) ⊓ B.X.twisted.M')
  ordinary : ∀ L, (A.stable q L).Presents (B.stable s (levis L)).tower
    (B.stable s (levis L)).raw (B.stable s (levis L)).root

variable {A B q s}

theorem InnerLink.value_eq (h : InnerLink A B q s) :
    A.innerValues.value q = B.innerValues.value s := by
  unfold EpsilonValues.value
  apply Fintype.sum_equiv h.levis
  intro L
  have hv : (A.stable q L).value = (B.stable s (h.levis L)).value :=
    (A.stable q L).value_eq (h.ordinary L)
  simp only [innerValues, stableDescentCoeff, sJ, h.determinant, h.index, hv]

variable (A)

/-- Ordinary Lie class sums, including the determinant of the Levi map. -/
def barredRow (L : A.Λ) : LieDescentRow.{t,a,b,i,j,k} U.F where
  D := (A.row L).X.ordinary.data ((A.row L).X.image (A.row L).b)
  m := (A.row L).X.ordinary.measures ((A.row L).X.image (A.row L).b)
  factor := (A.row L).X.character (A.row L).b
  scalar := A.X.dI L

theorem ordinary_rows : A.ordinary = ∑ L, (A.barredRow L).value := rfl

end CompactLieData

namespace Unramified

variable (U : ModelField E) (p : ℕ) (P : InducedRegular.{x,y,z,t,e,l} U.F)

/-- Compact Lie data for the transfer and for the induced groups.
The two kinds of inner links track the original lifts and proper recursive
lifts respectively. -/
structure CompactRegular where
  main : CompactLieData.{t,u,v,w,a,b,i,j,k} U p
  lifts : P.D.inducedElliptic ≃ main.X.twisted.inducedElliptic
  levi : P.D.leviIndex = main.X.twisted.leviIndex
  ambient : ∀ q, P.D.ambientIndex q = main.X.twisted.ambientIndex (lifts q)
  node : P.Y → CompactLieData.{t,u,v,w,a,b,i,j,k} U p
  row : ∀ n, TrivialLiftRow P.tower n (node n).X.twisted
  root : ∀ q, CompactLieData.InnerLink main (node (P.root q))
    (lifts q) ((row (P.root q)).lifts none)
  proper : ∀ n s, CompactLieData.InnerLink (node n) (node (P.tower.child n s))
    ((row n).lifts (some s)) ((row (P.tower.child n s)).lifts none)

namespace CompactRegular

variable {U p P} (C : CompactRegular.{t,u,v,w,a,b,i,j,k,x,y,z,e,l} U p P)

/-- Group-to-Lie expansions for the transferred value and the ordinary
auxiliary values, prior to either Lie identity. -/
def Descends (j : P.L.rows.regular) : Prop :=
  LieDescentRow.Groups C.main.barredRow (P.transferTerm j) ∧
    ∀ n, P.CenterExpansion j n (C.node n).barredRow

theorem expansions {j : P.L.rows.regular} (h : C.Descends j) :
    (P.sums j).transferred = C.main.ordinary ∧ ∀ n, P.raw j n = (C.node n).ordinary :=
  ⟨(LieDescentRow.sum_eq _ h.1).trans C.main.ordinary_rows.symm,
    fun n => (P.raw_eq j n (h.2 n)).trans (C.node n).ordinary_rows.symm⟩

def standard : Prop := C.main.standard ∧ ∀ n, (C.node n).standard

def nonstandard : Prop := C.main.nonstandard ∧ ∀ n, (C.node n).nonstandard

theorem coefficient (q : P.D.inducedElliptic) :
    P.D.coefficient q = C.main.X.twisted.coefficient (C.lifts q) := by
  rw [EndoscopicLifts.coefficient, EndoscopicLifts.coefficient, C.levi, C.ambient]

/-- Pull back the stable descent values through the original lifts. -/
theorem endoscopic_eq (j : P.L.rows.regular)
    (h : ∀ n, P.tower.stable (P.raw j) n = (C.node n).innerValues.value ((C.row n).lifts none)) :
    (P.sums j).endoscopic = endoscopicRegularSum C.main.X.twisted C.main.innerValues.value := by
  unfold RegularSummands.endoscopic endoscopicRegularSum
  apply Fintype.sum_equiv C.lifts
  intro q
  rw [C.coefficient, P.stable, h, (C.root q).value_eq]

end CompactRegular

/-- Conditional regular reduction using support exclusion, cancellation
by conjugation or a compact presentation with both group expansions. -/
def RegularDescentStatement : Prop :=
  ∀ {E : Type t} [Field E] [ValuativeRel E] (U : ModelField E) [CharZero U.F]
    (p : ℕ) [CharP (IsLocalRing.ResidueField (valuation E).integer) p], p.Prime →
    ∀ (ι : Type r) (P : ι → InducedRegular.{x,y,z,t,e,l} U.F),
    (∀ d j, (P d).Excluded j ∨ (P d).Cancelled.{x,y,z,t,e,l,a,b,i,j,k,v} j ∨
      ∃ C : CompactRegular.{t,u,v,w,a,b,i,j,k,x,y,z,e,l} U p (P d),
        C.Descends j ∧ C.standard ∧ C.nonstandard) →
    RegularSupportIdentity (fun d => (P d).L.rows.regular)
      (fun d j => ((P d).sums j).endoscopic) (fun d j => ((P d).sums j).transferred) ∧
    ∃ h : ∀ d, (P d).Comparison,
      RegularData.OnRegular (fun d => (P d).toRegular (h d)) ∧
      ∀ d j, ((P d).toRegular (h d)).endoscopic ((P d).B.eval j.val) = ((P d).sums j).endoscopic ∧
        ((P d).toRegular (h d)).transferred ((P d).B.eval j.val) = ((P d).sums j).transferred

end Unramified
end Langlands.Endoscopy.Weighted
