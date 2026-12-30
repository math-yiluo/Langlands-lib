import Langlands.Endoscopy.Weighted.PinnedIntegralSupport

/-! # Integral torsion support for the whole auxiliary tower -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped ValuativeRel CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Weighted.Unramified.PinnedArgument
open GroupScheme GaloisPointComparison CharZeroLocalField
open SimultaneousTransfer RationalLie CentralProjection Nonstandard
attribute [local instance] diagramTopology

universe v e a b d s t u z k r
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Project
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {P Q : InducedRegular.{a,b,d,0,e,0} F}
  {j : P.L.rows.regular} {q : Q.L.rows.regular} {n : P.Y}
  (A : PinnedArgument.{v,e,a,b,d} P j) (B : PinnedArgument.{v,e,a,b,d} Q q)

/-- Projection of the endoscopic points via a map of their integral models. -/
def Projects : Prop :=
  ∃ f : B.D.H ⟶ A.D.H, Nonempty (B.D.N.Hom A.D.N f) ∧
    B.D.H.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) B.point = A.point

def RegularPoint : Prop := IsMulCommutative (Subgroup.centralizer ({A.point} : Set _))

theorem supported_of_lift (hr : A.RegularPoint) (π : A.Projects B) (h : B.Supported) :
    A.Supported := by
  obtain ⟨f, ⟨φ⟩, hx⟩ := π
  exact IntegralSupport.project h f φ hx (B.L.rational _) (A.L.rational _) hr

/-- Only translates at a height attained on the unit are tested. The
coefficient comparison includes the character of that translate. -/
def ProjectedRows (X : AuxiliaryArgument.{e,a,b,d,t} P j n) : Prop :=
  ∀ c, X.rows.height.v c * X.rows.height.y (X.p j.val) ∈
      X.rows.height.h '' (P.aux n).ordinary.coset →
    X.MissAt c ∨ ∃ (Q : InducedRegular.{a,b,d,0,e,0} F) (q : Q.L.rows.regular)
      (B : PinnedArgument.{v,e,a,b,d} Q q),
      (⟨(P.aux n).aux, (P.aux n).ordinary, X.rows.translatedRow X.index c⟩ :
        Σ R : Tests.{a,b}, Ordinary R × (R.Index →₀ ℂ)) =
      ⟨Q.A, Q.R, (↑((P.aux n).χ c) : ℂ) • Q.L.rows.coeff q⟩ ∧
      A.Projects B ∧ B.Inertia.{v,e,a,b,d,s}

theorem exclude_rows (ht : PinnedTorsionCoordinatesStatement) (hr : A.RegularPoint)
    (h : ¬ A.Supported) {X : AuxiliaryArgument.{e,a,b,d,t} P j n}
    (H : A.ProjectedRows.{v,e,a,b,d,s,t} X) : X.FullExclusionAt.{v,e,a,b,d,s,t} := by
  intro c hc
  rcases H c hc with miss | ⟨Q, q, B, he, π, hb⟩
  · exact .inl miss
  · exact .inr ⟨Q, q, he, B.exclusion ht hb (fun hB => h (A.supported_of_lift B hr π hB))⟩

/-- An integral support failure downstairs suffices to kill both sides
without any Lie hypotheses or change of field. -/
theorem zero (ht : PinnedTorsionCoordinatesStatement) (hr : A.RegularPoint)
    (h : ¬ A.Supported) (H : A.Inertia.{v,e,a,b,d,s})
    (aux : ∀ n, ∃ X : AuxiliaryArgument.{e,a,b,d,t} P j n, A.ProjectedRows.{v,e,a,b,d,s,t} X) :
    (P.sums j).endoscopic = 0 ∧ (P.sums j).transferred = 0 := by
  refine ⟨P.endoscopic_zero_of_raw j ?_, (A.exclusion ht H h).zero⟩
  intro n
  obtain ⟨X, hx⟩ := aux n
  exact X.full_zero (A.exclude_rows ht hr h hx)

end Project

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular}
  (A : PinnedArgument.{v,e,a,b,d} P j)

/-- Recover a presentation for the regular comparison. The local models
and full expansion are required only for points passing the integral test. -/
theorem presentation (N : ℕ) (ht : PinnedTorsionCoordinatesStatement) (hr : A.RegularPoint)
    (off : ¬ A.Supported → A.Inertia.{v,e,a,b,d,s} ∧
      ∀ n, ∃ X : AuxiliaryArgument.{e,a,b,d,t} P j n, A.ProjectedRows.{v,e,a,b,d,s,t} X)
    (onUnit : A.Supported → ∃ D : FullExpansion.{v,e,a,b,d,s,t,u,z,k} U P j,
      Nonempty (D.Models.{v,e,a,b,d,s,t,u,z,k,r} N)) :
    ∃ G : FullSupport.{v,e,a,b,d,s,t,u,z,k} U P j, G.Models.{v,e,a,b,d,s,t,u,z,k,r} N := by
  by_cases h : A.Supported
  · obtain ⟨D, M⟩ := onUnit h
    exact ⟨.compact D, M⟩
  obtain ⟨H, aux⟩ := off h
  refine ⟨.vanishing (A.exclusion ht H h) ?_, trivial⟩
  intro n
  obtain ⟨X, hx⟩ := aux n
  exact ⟨X, A.exclude_rows ht hr h hx⟩

end Langlands.Endoscopy.Weighted.Unramified.PinnedArgument
