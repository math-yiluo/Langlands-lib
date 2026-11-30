import Langlands.Representation.Aubert.General.JacquetFiniteGeneration
import Langlands.Representation.Aubert.General.JacquetAdmissibility
import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor

/-!
# Finite length of Jacquet modules from admissibility and finite type

A generic form of the argument of Renard VI.6.4 for the actual normalized
Jacquet functor `jacquetFunctor h hU` of a decomposition `P = M ⋉ U` with
compact quotient `G/P`: a finite-length representation is admissible and of
finite type, its Jacquet module is again admissible (Corollaire of VI.6.1) and
of finite type (VI.1.3), and Howe's criterion on `M` gives finite length.
Admissibility of finite-length inputs and Howe's criterion on `M` are
hypotheses here.
-/

noncomputable section

namespace Langlands.Aubert.General

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G}

/-- **Renard VI.6.4, generic assembly.** For `P = M ⋉ U` with `U` closed, compact
quotient `G/P` and a compact-open Iwahori contraction basis, if finite-length smooth
representations of `G` are admissible and admissible finitely generated smooth
representations of `M` have finite length, then the normalized Jacquet functor
preserves finite length. -/
theorem preservesFiniteLength_jacquetFunctor_of_iwahoriContraction
    (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
    [CompactSpace (Induction.LeftQuotient P)] (Ubar : Subgroup G)
    (hbasis : Jacquet.HasIwahoriContractionBasis U M Ubar)
    (hinput : ∀ A : SmoothRep.{0, uG, uV} ℂ G,
      A.HasFiniteLength → A.IsAdmissible)
    (hhowe : ∀ B : SmoothRep.{0, uG, uV} ℂ M,
      B.IsAdmissible →
        Module.Finite (MonoidAlgebra ℂ M) B.representation.asModule →
          B.HasFiniteLength) :
    SmoothRep.PreservesFiniteLength (jacquetFunctor.{uG, uV} h hU) := by
  intro A hA
  exact hhowe ((jacquetFunctor h hU).obj A)
    (isAdmissible_jacquetFunctor_obj_of_iwahoriContraction
      h hU Ubar hbasis A (hinput A hA))
    (JacquetFiniteGeneration.finite_of_hasFiniteLength_of_compactQuotient h hU A hA)

end Langlands.Aubert.General
