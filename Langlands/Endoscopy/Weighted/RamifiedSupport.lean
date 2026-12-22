import Langlands.Endoscopy.Weighted.RegularGeometry

/-! # Ramified descent when some matching rows have empty support -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified
open RationalLie CentralProjection

universe v w e k a b d s t

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {P : InducedRegular.{a,b,d,0,e,0} F} {j : P.L.rows.regular} {n : P.Y}

/-- A cover is required only if some conjugate of a matching point
meets the unit. -/
def RamifiedTransfer (P : InducedRegular.{a,b,d,0,e,0} F) (j : P.L.rows.regular) : Prop :=
  ∀ i k, P.L.U.diagram k (P.L.q j.val) (P.L.p i) →
    ∀ g, P.R.space.conj g (P.L.incl (P.L.p i)) ∈ P.R.coset →
    ∃ T : CoverPresentation.{v,w,e,k,a,b,d,s} P j, T.Ramified

private def emptyRows (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : PEmpty.{e+1} → LieDescentRow.{0,0,0,e,e,k} F :=
  fun x => x.elim

private theorem empty_groups {I : Type*} [Fintype I] {f : I → ℂ} (hf : ∀ i, f i = 0) :
    LieDescentRow.Groups (emptyRows.{e,k} F) f := by
  refine ⟨1, Nat.zero_lt_one, fun x => x.elim, fun i => ?_⟩
  simp [hf]

theorem RamifiedTransfer.cancellation (h : RamifiedTransfer.{v,w,e,k,a,b,d,s} P j)
    (hc : ToralOrbitClosedStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) :
    ∃ (Λ : Type e) (_ : Fintype Λ) (W : Λ → LieDescentRow.{0,0,0,e,e,k} F),
      LieDescentRow.Groups W (P.transferTerm j) ∧ ∀ r, (W r).Cancels := by
  by_cases hT : ∃ T : CoverPresentation.{v,w,e,k,a,b,d,s} P j, T.Ramified
  · obtain ⟨T, hT⟩ := hT
    exact T.cancellation hc hr ht hT
  refine ⟨_, inferInstanceAs (Fintype PEmpty.{e+1}), emptyRows F, empty_groups ?_, fun x => x.elim⟩
  intro i
  have hm (g : P.R.G) : P.R.space.conj g ((P.sums j).δ i) ∉ P.R.coset := by
    obtain ⟨he, -, l, hl, -⟩ := (P.diagrams j).2 i
    rw [he]
    exact fun hg => hT (h _ l hl g hg)
  have hz := LinearMap.mem_ker.mp (offUnitSpan_le_ker.{a,b,0,e,0} F P.R P.top
    (Submodule.subset_span ⟨_, _, _, P.integrals j i, hm⟩))
  have hp := P.comparison unitEvaluation.2.2 movingOrder
  rw [InducedRegular.transferTerm, ← hp.integral j i, hz, mul_zero, zero_div]

namespace AuxiliaryArgument

variable (A : AuxiliaryArgument.{e,a,b,d,t} P j n)

/-- The height of the unit is constant and the kernel on the center is
integral. Only a translate meeting this height requires a comparison of
its coefficients with an ordinary transfer. -/
structure Ramified : Prop where
  kernel : A.rows.height.v.ker ≤ (P.aux n).measure.K
  constant : ∀ x ∈ (P.aux n).ordinary.coset, ∀ y ∈ (P.aux n).ordinary.coset,
    A.rows.height.h x = A.rows.height.h y
  transfer : ∀ c, A.rows.height.v c * A.rows.height.y (A.p j.val) ∈
      A.rows.height.h '' (P.aux n).ordinary.coset →
    ∃ (Q : InducedRegular.{a,b,d,0,e,0} F) (q : Q.L.rows.regular),
      (⟨(P.aux n).aux, (P.aux n).ordinary, A.rows.translatedRow A.index c⟩ :
        Σ B : Tests.{a,b}, Ordinary B × (B.Index →₀ ℂ)) =
      ⟨Q.A, Q.R, (↑((P.aux n).χ c) : ℂ) • Q.L.rows.coeff q⟩ ∧
      RamifiedTransfer.{v,w,e,k,a,b,d,s} Q q

theorem ramified_cancellation (h : Ramified.{v,w,e,k,a,b,d,s,t} A)
    (hc : ToralOrbitClosedStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) :
    ∃ (Λ : Type e) (_ : Fintype Λ) (W : Λ → LieDescentRow.{0,0,0,e,e,k} F),
      P.CenterExpansion j n W ∧ ∀ r, (W r).Cancels := by
  have hp := P.comparison unitEvaluation.2.2 movingOrder
  by_cases hhit : ∃ c, A.rows.height.v c * A.rows.height.y (A.p j.val) ∈
      A.rows.height.h '' (P.aux n).ordinary.coset
  · obtain ⟨c, hh⟩ := hhit
    obtain ⟨Q, q, he, hQ⟩ := h.transfer c hh
    obtain ⟨x, hx, hx'⟩ := hh
    have hunit : A.rows.height.UnitFiber j.val c :=
      ⟨h.kernel, fun y hy => (h.constant y hy x hx).trans hx'⟩
    obtain ⟨Λ, fi, W, hg, hw⟩ := hQ.cancellation hc hr ht
    have hq := Q.comparison unitEvaluation.2.2 movingOrder
    exact ⟨Λ, fi, W, InducedRegular.center_of_transfer hp hq hunit
      (A.rows.liftAt A.index c hq he) hg, hw⟩
  have hd : (P.aux n).DisjointCells ∅ := by
    intro x hx
    exact (Finset.notMem_empty _ hx).elim
  have hz (c) : (P.aux n).ordinary.r ((P.aux n).atCenter c (P.B.eval j.val)) = 0 := by
    by_contra hn
    exact hhit ⟨c, A.rows.height.height_mem (eval_mem_geometricAt A.p j.val) c hn⟩
  have he : (P.aux n).Resolves ∅ (P.B.eval j.val) :=
    ⟨fun _ hx => (Finset.notMem_empty _ hx).elim, fun c _ => hz c⟩
  refine ⟨_, inferInstanceAs (Fintype PEmpty.{e+1}), emptyRows F, ?_, fun x => x.elim⟩
  exact ⟨∅, hd, he, (InducedRegular.raw_average hp j n).trans (centralSum _ _ _ hd _ he),
    empty_groups fun c => by rw [hz, mul_zero]⟩

end AuxiliaryArgument

/-- The support decisions for the main and each auxiliary group are
independent. In particular an empty main diagram locus does not determine
the support of the auxiliary rows. -/
structure RamifiedSupport (P : InducedRegular.{a,b,d,0,e,0} F) (j : P.L.rows.regular) : Prop where
  main : RamifiedTransfer.{v,w,e,k,a,b,d,s} P j
  node : ∀ n, ∃ A : AuxiliaryArgument.{e,a,b,d,t} P j n,
    A.Misses ∨ AuxiliaryArgument.Ramified.{v,w,e,k,a,b,d,s,t} A

theorem RamifiedSupport.cancelled (h : RamifiedSupport.{v,w,e,k,a,b,d,s,t} P j)
    (hc : ToralOrbitClosedStatement.{0}) (hr : CoverReductionStatement.{0})
    (ht : CoverTorusMeasuresStatement.{0}) :
    P.Cancelled.{a,b,d,0,e,0,0,0,e,e,k,e} j := by
  refine ⟨h.main.cancellation hc hr ht, fun n => ?_⟩
  obtain ⟨A, hA | hA⟩ := h.node n
  · exact .inl (A.offUnit hA)
  · exact .inr (A.ramified_cancellation hA hc hr ht)

end Langlands.Endoscopy.Weighted.Unramified
