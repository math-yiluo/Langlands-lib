import Langlands.Stabilization.Geometric.Descent.BoundedParts
import Langlands.Stabilization.Geometric.Descent.CentralJordanTransport

/-! # The central part of the rational calculation in (2.8) -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.MeasuredSystem

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {ζ : q.globalKernel.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {a : D.Γ}
    {C : CoefficientFamilies.{0,0,0,0} D}
    (L : MeasuredSystem W C a rationalComponentRatio unipotentBounded)

/-- Hypotheses at a central fibre. In the quasi-split case it suffices to
know that the central descendant presentations remain quasi-split. -/
def CentralData : Prop :=
  (G.toMultipleGroup.IsQuasiSplit →
    ∀ d h, (L.sum.term d h).H.toMultipleGroup.IsQuasiSplit) ∧
  (¬ G.toMultipleGroup.IsQuasiSplit →
    (∀ B ∈ W.cases, ∀ e, PreservesBoundedParts (B.C.proper.aux e)) ∧
    RealizesCentralParts q ζ S ∧
    ∀ d h, ∃ R : CentralTransfers M, R.InvariantForms W.b ∧
      Nonempty (InvariantTerm.CentralPresentation R W.b C (L.sum.term d h)))

/-- Whenever all groups in the formula are quasi-split the defining
normalization of the endoscopic recursion reduces it to ordinary descent. -/
theorem quasi_descent (ha : D.admissibleΓ a) (hg : G.toMultipleGroup.IsQuasiSplit)
    (hh : ∀ d h, (L.sum.term d h).H.toMultipleGroup.IsQuasiSplit) :
    L.sum.EndoscopicDescent C := by
  have he : L.sum.endoscopicInner = L.sum.inner := by
    apply L.sum.endoscopicInner_eq_inner
    intro d h
    change Set.EqOn (L.sum.term d h).C.aEndEll (L.sum.term d h).C.aEll
      (L.sum.term d h).D.Γunip
    intro x _
    exact DFunLike.congr_fun (((coefficientRecursion (L.sum.term d h).C).2.2.2.2.1
      (hh d h) .elliptic x.1).1) x.2
  have htop : C.aEndEll a = C.aEll a :=
    DFunLike.congr_fun (((coefficientRecursion C).2.2.2.2.1 hg .elliptic a.1).1) a.2
  unfold InvariantSum.EndoscopicDescent InvariantSum.endoscopicValue
  rw [he, htop]
  exact L.descent unipotentOutside rationalUnipotentRatio unipotentCentralProjection
    unipotentClass invariantDescent ha

/-- This case uses no comparison theorem on groups of equal dimension. -/
theorem central_descent (ha : D.admissibleΓ a) (hc : CentralΓ q D a)
    (h : L.CentralData) : L.sum.EndoscopicDescent C := by
  by_cases hg : G.toMultipleGroup.IsQuasiSplit
  · exact L.quasi_descent ha hg (h.1 hg)
  obtain ⟨ht, hl, hp⟩ := h.2 hg
  refine (L.sum.central_descent_iff hc C).mpr ⟨L.central_zero ht hl hc, ?_⟩
  intro d hd
  obtain ⟨R, hi, ⟨P⟩⟩ := hp d hd
  exact P.nonquasi W.solves hi hg ha

end Langlands.Stabilization.Geometric.Descent.MeasuredSystem
