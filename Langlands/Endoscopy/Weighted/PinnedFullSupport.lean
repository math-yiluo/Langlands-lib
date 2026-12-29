import Langlands.Endoscopy.Weighted.PinnedFullExpansion

/-! # Strongly regular support with full derived matching -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme RationalLie CentralProjection SimultaneousTransfer Nonstandard
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
open CentralizerArrangement.CoverCells.Heights.Measures

universe v e a b d s t u z k r
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {P : InducedRegular.{a,b,d,0,e,0} F}
  {j : P.L.rows.regular} {n : P.Y}

/-- Supply ramified data only if some matched conjugate meets the unit. -/
def FullExclusion (P : InducedRegular.{a,b,d,0,e,0} F) (j : P.L.rows.regular) : Prop :=
  ∀ i h, P.L.U.diagram h (P.L.q j.val) (P.L.p i) →
    ∀ g, P.R.space.conj g (P.L.incl (P.L.p i)) ∈ P.R.coset →
      ∃ A : FullTwists.{v,e,a,b,d,s} P j, Nonempty A.Ramified

theorem FullExclusion.zero (h : FullExclusion.{v,e,a,b,d,s} P j) :
    (P.sums j).transferred = 0 := by
  by_cases hr : ∃ A : FullTwists.{v,e,a,b,d,s} P j, Nonempty A.Ramified
  · obtain ⟨_, ⟨R⟩⟩ := hr
    exact R.zero
  have hp := P.comparison unitEvaluation.2.2 movingOrder
  apply Finset.sum_eq_zero
  intro l _
  have hm (g : P.R.G) : P.R.space.conj g ((P.sums j).δ l) ∉ P.R.coset := by
    obtain ⟨he, -, t, ht, -⟩ := (P.diagrams j).2 l
    rw [he]
    exact fun hg => hr (h _ t ht g hg)
  have hz := LinearMap.mem_ker.mp (offUnitSpan_le_ker.{a,b,0,e,0} F P.R P.top
    (Submodule.subset_span ⟨_, _, _, P.integrals j l, hm⟩))
  rw [← hp.integral j l, hz, mul_zero, zero_div]

namespace AuxiliaryArgument
variable (A : AuxiliaryArgument.{e,a,b,d,t} P j n)

/-- Off-unit support can be checked separately for each translated row. -/
def MissAt (c : (P.aux n).C) : Prop :=
  ∃ T : OrbitalTopology (P.aux n).ordinary, ∀ i ∈ (A.rows.translatedRow A.index c).support,
    ∃ δ H x, @IsUnitEvaluation.{a,b,e,0,0} F _ _ _ _ (P.aux n).aux (P.aux n).ordinary T.topX
      ((P.aux n).aux.eval i) δ H x ∧ ∀ g, (P.aux n).ordinary.space.conj g δ ∉ (P.aux n).ordinary.coset

omit [CharZero F] in
theorem missAt_zero {c : (P.aux n).C} (h : A.MissAt c) :
    (P.aux n).ordinary.r ((P.aux n).atCenter c (P.B.eval j.val)) = 0 := by
  obtain ⟨T, ht⟩ := h
  apply LinearMap.mem_ker.mp
  apply offUnitSpan_le_ker.{a,b,0,e,0} F _ T
  rw [show j.val = A.index.val from rfl, A.rows.atCenter_row, Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span (ht i hi))

/-- The alternative between missing the unit and cancellation after
matching may vary with the central translate. -/
def FullExclusionAt : Prop :=
  ∀ c, A.rows.height.v c * A.rows.height.y (A.p j.val) ∈
      A.rows.height.h '' (P.aux n).ordinary.coset →
    A.MissAt c ∨ ∃ (Q : InducedRegular.{a,b,d,0,e,0} F) (q : Q.L.rows.regular),
      (⟨(P.aux n).aux, (P.aux n).ordinary, A.rows.translatedRow A.index c⟩ :
        Σ B : Tests.{a,b}, Ordinary B × (B.Index →₀ ℂ)) =
      ⟨Q.A, Q.R, (↑((P.aux n).χ c) : ℂ) • Q.L.rows.coeff q⟩ ∧
      FullExclusion.{v,e,a,b,d,s} Q q

theorem full_zero (h : A.FullExclusionAt.{v,e,a,b,d,s,t}) : P.raw j n = 0 := by
  obtain ⟨V, -, -, he⟩ := (P.comparison unitEvaluation.2.2 movingOrder).reduce j n
  rw [he]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hz : (P.aux n).ordinary.r ((P.aux n).atCenter c (P.B.eval j.val)) = 0
  · rw [hz, mul_zero]
  rcases h c (A.rows.height.height_mem (eval_mem_geometricAt A.p j.val) c hz) with
    hm | ⟨Q, q, hc, hr⟩
  · exact (hz (A.missAt_zero hm)).elim
  have hq := Q.comparison unitEvaluation.2.2 movingOrder
  exact ((A.rows.liftAt A.index c hq hc).eval hq).trans hr.zero

end AuxiliaryArgument

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {Q : InducedRegular.{a,b,d,0,e,0} U.F} {q : Q.L.rows.regular}

/-- The geometric alternatives at a regular argument, independent of the
Lie equations and of any change of field. -/
inductive FullSupport (U : ModelField E) [CharZero U.F]
    (Q : InducedRegular.{a,b,d,0,e,0} U.F) (q : Q.L.rows.regular) where
  | vanishing (main : FullExclusion.{v,e,a,b,d,s} Q q)
      (aux : ∀ n, ∃ A : AuxiliaryArgument.{e,a,b,d,t} Q q n,
        AuxiliaryArgument.FullExclusionAt.{v,e,a,b,d,s,t} A)
  | compact (D : FullExpansion.{v,e,a,b,d,s,t,u,z,k} U Q q)

namespace FullSupport
variable (G : FullSupport.{v,e,a,b,d,s,t,u,z,k} U Q q)

def Standard : Prop := match G with
  | .vanishing .. => True
  | .compact D => D.Standard

def Paired : Prop := match G with
  | .vanishing .. => True
  | .compact D => D.Paired

def Models (N : ℕ) : Prop := match G with
  | .vanishing .. => True
  | .compact D => Nonempty (D.Models.{v,e,a,b,d,s,t,u,z,k,r} N)

theorem identity (hs : G.Standard) (hn : G.Paired) :
    (Q.sums q).endoscopic = (Q.sums q).transferred := by
  cases G with
  | compact D => exact D.identity hs hn
  | vanishing main aux =>
    rw [main.zero]
    apply Q.endoscopic_zero_of_raw q
    intro n
    obtain ⟨A, h⟩ := aux n
    exact A.full_zero h

theorem specialize {N : ℕ} (m : G.Models.{v,e,a,b,d,s,t,u,z,k,r} N)
    (h2 : 2 < ringChar (LocalField.ResidueField U.F))
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)))
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
    (hs : StandardLaurentInput.{r} (LocalField.ResidueField U.F) N)
    (hn : PairedLaurentInput.{r} (LocalField.ResidueField U.F) N) :
    G.Standard ∧ G.Paired := by
  cases G with
  | vanishing _ _ => exact ⟨trivial, trivial⟩
  | compact D =>
    obtain ⟨M⟩ : Nonempty (D.Models.{v,e,a,b,d,s,t,u,z,k,r} N) := m
    exact M.specialize h2 hg H hs hn

end FullSupport
end Langlands.Endoscopy.Weighted.Unramified
