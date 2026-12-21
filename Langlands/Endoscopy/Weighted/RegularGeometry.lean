import Langlands.Endoscopy.Weighted.AuxiliaryCover
import Langlands.Endoscopy.Weighted.CompactLocal

/-! # Geometric cases at a regular group argument -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie ValuativeRel

universe v w e k a b d s t u z r
variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular} {N : ℕ}

local notation "p₀" => ringChar (LocalField.ResidueField U.F)

/-- Geometric data for descent on the main transfer and at every node
of stable subtraction, with a common rank bound on the Lie models. -/
structure CompactCover (U : ModelField E) [CharZero U.F]
    (P : InducedRegular.{a,b,d,0,e,0} U.F) (j : P.L.rows.regular) (N : ℕ) where
  C : CompactRegular.{0,u,e,z,0,0,e,e,k,a,b,d,e,0} U (ringChar (LocalField.ResidueField U.F)) P
  main : CoverPresentation.{v,w,e,k,a,b,d,s} P j
  node : ∀ n, AuxiliaryCover.{v,w,e,k,a,b,d,s,t} P j n
  barred : main.Barred C.main
  auxiliary : ∀ n, (node n).cover.Barred (C.node n)
  models : CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} C.main N
  induced : ∀ n, CompactLieData.LocalModels.{u,e,z,0,0,e,e,k,r} (C.node n) N

namespace CompactCover
variable (B : CompactCover.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N)

def StandardSource : Prop := B.models.StandardSource ∧ ∀ n, (B.induced n).StandardSource

def PairedSource : Prop := B.models.PairedSource ∧ ∀ n, (B.induced n).PairedSource

theorem descends (hc : ToralOrbitClosedStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) : B.C.Descends j :=
  ⟨B.main.groups B.C.main hc hr ht B.barred,
    fun n => (B.node n).barred (B.C.node n) hc hr ht (B.auxiliary n)⟩

theorem lie (h2 : 2 < p₀) (hg : WaldspurgerGood N p₀)
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
    (hs : B.StandardSource) (hn : B.PairedSource) : B.C.standard ∧ B.C.nonstandard := by
  have hm := B.models.specialize h2 hg H hs.1 hn.1
  have h (n : P.Y) := (B.induced n).specialize h2 hg H (hs.2 n) (hn.2 n)
  exact ⟨⟨hm.1, fun n => (h n).1⟩, ⟨hm.2, fun n => (h n).2⟩⟩

end CompactCover

/-- Choose a support test, a ramified presentation, or a compact
presentation before imposing either positive characteristic Lie identity. -/
inductive RegularGeometry (U : ModelField E) [CharZero U.F]
    (P : InducedRegular.{a,b,d,0,e,0} U.F) (j : P.L.rows.regular) (N : ℕ) where
  | excluded (miss : ∀ r g, P.R.space.conj g ((P.sums j).δ r) ∉ P.R.coset)
      (aux : ∀ n, ∃ A : AuxiliaryArgument.{e,a,b,d,t} P j n, A.Misses)
  | ramified (main : CoverPresentation.{v,w,e,k,a,b,d,s} P j) (h : main.Ramified)
      (aux : ∀ n, (∃ A : AuxiliaryArgument.{e,a,b,d,t} P j n, A.Misses) ∨
        ∃ B : AuxiliaryCover.{v,w,e,k,a,b,d,s,t} P j n, B.cover.Ramified)
  | compact (B : CompactCover.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N)

namespace RegularGeometry
variable (G : RegularGeometry.{v,w,e,k,a,b,d,s,t,u,z,r} U P j N)

def StandardSource : Prop := match G with
  | .compact B => B.StandardSource
  | _ => True

def PairedSource : Prop := match G with
  | .compact B => B.PairedSource
  | _ => True

/-- Pass from geometry and local source equations to the hypotheses of
regular descent, retaining the chosen regular generator. -/
theorem cases_of_models (hc : ToralOrbitClosedStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) (h2 : 2 < p₀) (hg : WaldspurgerGood N p₀)
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
    (hs : G.StandardSource) (hn : G.PairedSource) :
    P.Excluded j ∨ P.Cancelled.{a,b,d,0,e,0,0,0,e,e,k,e} j ∨
      ∃ C : CompactRegular.{0,u,e,z,0,0,e,e,k,a,b,d,e,0} U p₀ P,
        C.Descends j ∧ C.standard ∧ C.nonstandard := by
  cases G with
  | excluded miss aux =>
    exact .inl ⟨miss, fun n => (aux n).elim fun A ha => A.offUnit ha⟩
  | ramified main h aux =>
    refine .inr (.inl ⟨main.cancellation hc hr ht h, fun n => ?_⟩)
    rcases aux n with ⟨A, ha⟩ | ⟨B, hb⟩
    · exact .inl (A.offUnit ha)
    · exact .inr (B.cancellation hc hr ht hb)
  | compact B =>
    exact .inr (.inr ⟨B.C, B.descends hc hr ht, B.lie h2 hg H hs hn⟩)

end RegularGeometry
end Langlands.Endoscopy.Weighted.Unramified
