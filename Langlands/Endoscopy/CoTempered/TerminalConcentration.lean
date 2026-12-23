import Langlands.Endoscopy.CoTempered.ComponentEuler
import Langlands.Endoscopy.CoTempered.RationalTerminalRank
import Langlands.Representation.Aubert.General.SharpAction
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Smooth.Admissibility.CoefficientQuotient

/-! # Concentration of the terminal complex under a change of group -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
universe u v

namespace Langlands.Aubert.General.Complex

variable {ι : Type u} [LinearOrder ι] [Fintype ι]
    {G H : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H]

/-- The conditions on the connected complex needed for the character
formula, before passing to the final quotient. -/
structure ParabolicFamily.Concentrated (C : ParabolicFamily ι G)
    (A : SmoothRep.{0,u,max u v} ℂ G) (m : ℕ) : Prop where
  degrees : ∀ k, IsAdmissible (degreeRepresentation C.P C.M C.U C.dec C.closed A k)
  exact_below : ∀ k < m,
    LinearMap.ker (differential C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A k).toLinearMap =
      boundary C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A k
  vanish : ∀ s : Finset ι, m < s.card → Subsingleton (Term C.P C.M C.U C.dec C.closed A s)

variable {C : ParabolicFamily ι G} {B : ParabolicFamily ι H} (E : FamilyChart C B)
    (A : SmoothRep.{0,u,max u v} ℂ G)

/-- A chart intertwines the action on every homogeneous degree. -/
def FamilyChart.degreeEquiv (k : ℕ) : Representation.Equiv
    ((degreeRepresentation C.P C.M C.U C.dec C.closed A k).comp E.e.toMonoidHom)
    (degreeRepresentation B.P B.M B.U B.dec B.closed (SmoothRep.pullback E.e A) k) where
  toLinearEquiv := E.degree A k
  isIntertwining' y := LinearMap.ext (E.degree_action A k y)

private theorem equiv_zero {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) : e 0 = 0 := map_zero e

/-- Check the three conditions in any coordinates respecting the ordered
parabolic family. -/
theorem FamilyChart.concentrated {m : ℕ}
    (h : B.Concentrated (SmoothRep.pullback E.e A) m) : C.Concentrated A m := by
  constructor
  · intro k
    exact (isAdmissible_comp_continuousMulEquiv_iff _ E.e).mp
      (isAdmissible_of_equiv (E.degreeEquiv A k).symm (h.degrees k))
  · intro k hk
    apply le_antisymm
    · intro x hx
      have hy : E.degree A k x ∈ boundary B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono
          (SmoothRep.pullback E.e A) k := by
        rw [← h.exact_below k hk]
        change differential B.P B.M B.U B.dec B.closed B.unimod B.anti B.mono
          (SmoothRep.pullback E.e A) k (E.degree A k x) = 0
        change differential C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A k x = 0 at hx
        rw [← E.degree_differential, hx]
        exact equiv_zero (E.degree A (k + 1))
      rw [← E.map_boundary A k] at hy
      obtain ⟨y,hy,eq⟩ := hy
      exact (E.degree A k).injective eq ▸ hy
    · intro x hx
      exact differential_of_boundary C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A k hx
  · intro s hs
    let f := SmoothRep.equivOfIso ((E.termIso.{u,u,v} s).app A)
    exact ⟨fun x y => f.injective ((h.vanish s hs).elim (f x) (f y))⟩

/-- The final quotient is admissible by surjectivity on compact invariants. -/
theorem ParabolicFamily.Concentrated.terminal {A : SmoothRep.{0,u,max u v} ℂ G} {m : ℕ}
    (h : C.Concentrated A m) :
    IsAdmissible (terminalRepresentation C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A m) :=
  isAdmissible_of_surjective_coefficients (compactOpenCofinal_of_nonarchimedean G)
    (terminalProjection C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono A m)
    (terminalProjection_surjective _ _ _ _ _ _ _ _ A m) (h.degrees m)

end Langlands.Aubert.General.Complex

namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Aubert.General

/-- Concentration in a connected chart yields all exactness and
admissibility hypotheses for the full terminal extension. -/
theorem exactTerminal_of_chart {ι : Type u} [LinearOrder ι] [Fintype ι]
    {G : Type u} [Group G] [TopologicalSpace G] {K : Subgroup G}
    [LocallyCompactSpace K] [NonarchimedeanGroup K] {D : IndexTwo K}
    (C : D.TerminalData ι) {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {B : Complex.ParabolicFamily ι H}
    (E : Complex.FamilyChart C.family B) (A : SmoothRep.{0,u,max u v} ℂ G) {m : ℕ}
    (h : B.Concentrated (SmoothRep.pullback E.e (SmoothRep.restrictSubgroup K A)) m) :
    ExactTerminal C A m := by
  have a := E.concentrated (SmoothRep.restrictSubgroup K A) h
  exact ⟨a.degrees, a.exact_below, a.vanish, a.terminal⟩

end Langlands.Endoscopy.CoTempered.ComponentEuler
