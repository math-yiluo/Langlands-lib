import Langlands.Endoscopy.Weighted.PinnedPositiveExpansion

/-! # Support and ramified cancellation for transported group measures -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme RationalLie CentralProjection SimultaneousTransfer Nonstandard
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v e a b d s t u z k r
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {P : InducedRegular.{a,b,d,0,e,0} F}
  {j : P.L.rows.regular} {n : P.Y}

/-- The ramified test after selecting a single ambient row and
normalizing its original connected measures. -/
structure PinnedRamified (P : InducedRegular.{a,b,d,0,e,0} F) (j : P.L.rows.regular) where
  D : DiagramReference F
  G : GroupScheme (Spec (CommRingCat.of F))
  [affG : IsAffineHom G.X.hom]
  X : Type v
  B : TwistedSpace (rationalPoints G) X
  U : TwistedUnit B
  m : D.G ⟶ G
  V : TwistedUnit P.R.space
  T : TwistedLeviModel B U m
  E : TwistChart U V
  W : PositiveAmbient j T E
  I : PinnedLevi T W.chart
  K : PinnedField T
  neutral : (P.divideAt j W.volume W.volume_pos).L.NeutralConjugacy
  count : ℕ
  J : Type s
  [classes : Fintype J]
  S : SurvivingClasses (P.divideAt j W.volume W.volume_pos)
    (P.dividedIndex j W.volume W.volume_pos) (fun _ : Fin count => J)
  position : ∀ y, PinnedLevi.ExponentialPosition I K S y
  transfer : ∀ y, (position y).Transfer
  chamber : ∀ y, (position y).shift.m.RationalChamber
  source : ∀ y, (position y).shift.n.UnramifiedTorus
  ramified : ∀ y, ¬ (position y).shift.m.UnramifiedTorus
  roots : ∀ y, (transfer y).chart.target.NeutralRoots

namespace PinnedRamified
attribute [instance] affG classes
variable (A : PinnedRamified.{v,e,a,b,d,s} P j)

include A in
theorem transferred_zero : (P.sums j).transferred = 0 := by
  have h := PinnedLevi.ExponentialPosition.Transfer.transferred_zero
    A.position A.transfer A.chamber A.source A.ramified A.roots A.W.normalized A.neutral
  rw [P.divided_transfer] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast A.W.volume_pos.ne')

end PinnedRamified

/-- Only a diagram meeting the unit needs ramified descent. -/
def PinnedMissOrRamified (P : InducedRegular.{a,b,d,0,e,0} F) (j : P.L.rows.regular) : Prop :=
  ∀ i h, P.L.U.diagram h (P.L.q j.val) (P.L.p i) →
    ∀ g, P.R.space.conj g (P.L.incl (P.L.p i)) ∈ P.R.coset →
      Nonempty (PinnedRamified.{v,e,a,b,d,s} P j)

theorem PinnedMissOrRamified.zero (h : PinnedMissOrRamified.{v,e,a,b,d,s} P j) :
    (P.sums j).transferred = 0 := by
  by_cases ha : Nonempty (PinnedRamified.{v,e,a,b,d,s} P j)
  · exact (Classical.choice ha).transferred_zero
  have hp := P.comparison unitEvaluation.2.2 movingOrder
  apply Finset.sum_eq_zero
  intro l _
  have hm (g : P.R.G) : P.R.space.conj g ((P.sums j).δ l) ∉ P.R.coset := by
    obtain ⟨he, -, t, ht, -⟩ := (P.diagrams j).2 l
    rw [he]
    exact fun hg => ha (h _ t ht g hg)
  have hz := LinearMap.mem_ker.mp (offUnitSpan_le_ker.{a,b,0,e,0} F P.R P.top
    (Submodule.subset_span ⟨_, _, _, P.integrals j l, hm⟩))
  rw [← hp.integral j l, hz, mul_zero, zero_div]

namespace AuxiliaryArgument
variable (A : AuxiliaryArgument.{e,a,b,d,t} P j n)

/-- The comparison is on coefficient rows at translates whose heights
occur on the unit. There need not be a unique such translate. -/
def PinnedVanishing : Prop :=
  ∀ c, A.rows.height.v c * A.rows.height.y (A.p j.val) ∈
      A.rows.height.h '' (P.aux n).ordinary.coset →
    ∃ (Q : InducedRegular.{a,b,d,0,e,0} F) (q : Q.L.rows.regular),
      (⟨(P.aux n).aux, (P.aux n).ordinary, A.rows.translatedRow A.index c⟩ :
        Σ B : Tests.{a,b}, Ordinary B × (B.Index →₀ ℂ)) =
      ⟨Q.A, Q.R, (↑((P.aux n).χ c) : ℂ) • Q.L.rows.coeff q⟩ ∧
      PinnedMissOrRamified.{v,e,a,b,d,s} Q q

theorem pinned_zero (h : PinnedVanishing.{v,e,a,b,d,s,t} A) : P.raw j n = 0 := by
  have hp := P.comparison unitEvaluation.2.2 movingOrder
  obtain ⟨V, -, -, he⟩ := hp.reduce j n
  rw [he]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hz : (P.aux n).ordinary.r ((P.aux n).atCenter c (P.B.eval j.val)) = 0
  · rw [hz, mul_zero]
  obtain ⟨Q, q, hc, hr⟩ := h c (A.rows.height.height_mem (eval_mem_geometricAt A.p j.val) c hz)
  have hq := Q.comparison unitEvaluation.2.2 movingOrder
  exact ((A.rows.liftAt A.index c hq hc).eval hq).trans hr.zero

end AuxiliaryArgument

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]

/-- The regular support alternatives, before the two Lie equations. -/
inductive PinnedPositiveSupport (U : ModelField E) [CharZero U.F]
    (Q : InducedRegular.{a,b,d,0,e,0} U.F) (q : Q.L.rows.regular) (N : ℕ) where
  | vanishing (main : PinnedMissOrRamified.{v,e,a,b,d,s} Q q)
      (aux : ∀ n, ∃ A : AuxiliaryArgument.{e,a,b,d,t} Q q n,
        A.Misses ∨ AuxiliaryArgument.PinnedVanishing.{v,e,a,b,d,s,t} A)
  | compact (B : PinnedPositiveExpansion.{v,e,a,b,d,s,t,u,z,k,r} U Q q N)

namespace PinnedPositiveSupport
variable {Q : InducedRegular.{a,b,d,0,e,0} U.F} {q : Q.L.rows.regular} {N : ℕ}
  (G : PinnedPositiveSupport.{v,e,a,b,d,s,t,u,z,k,r} U Q q N)

def StandardSource : Prop := match G with
  | .compact B => B.StandardSource
  | .vanishing .. => True

def PairedSource : Prop := match G with
  | .compact B => B.PairedSource
  | .vanishing .. => True

theorem identity (h2 : 2 < ringChar (LocalField.ResidueField U.F))
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)))
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
    (hs : G.StandardSource) (hn : G.PairedSource) :
    (Q.sums q).endoscopic = (Q.sums q).transferred := by
  cases G with
  | compact B => exact B.identity h2 hg H hs hn
  | vanishing main aux =>
    rw [main.zero]
    apply Q.endoscopic_zero_of_raw q
    intro n
    obtain ⟨A, h | h⟩ := aux n
    · exact Q.offUnit_zero q (Q.comparison unitEvaluation.2.2 movingOrder) n (A.offUnit h)
    · exact A.pinned_zero h

end PinnedPositiveSupport
end Langlands.Endoscopy.Weighted.Unramified
