import Langlands.Representation.Aubert.General.AlternatingOperator
import Langlands.Representation.Smooth.IrreducibleCompositionFactors
import Langlands.Representation.Category.Subquotients

/-! # Constituents detected by the unadjusted alternating operator

If an irreducible representation `X` has nonzero coefficient in the class `D_G[A]` of the
unadjusted alternating operator `D_G = ∑_I (-1)^{|I|} i_I ∘ r_I` applied to a finite-length
representation `A`, then `X` is a subquotient of `i_I (r_I Z)` for some index set `I` and
some irreducible subquotient `Z` of `A`.
-/

noncomputable section

namespace Langlands.Aubert.General

open CategoryTheory SmoothRep SmoothRep.IrreducibleGrothendieckProof

universe uI uG uV

/-- Constituents detected by the unadjusted alternating operator.

Let `G` be a locally compact nonarchimedean group and `(P_I, M_I, U_I)`, for `I` running
over the finite subsets of a finite type `ι`, semidirect decompositions with `U_I` closed
for which normalized induction and normalized Jacquet restriction preserve finite length
and short exact sequences of finite-length representations (`ParabolicFiniteLength`), so
that `D_G = alternatingOperator P M U h hU hfl` is defined on the exact finite-length
Grothendieck group. Let `A` be a smooth representation of finite length and `X` an
irreducible smooth representation of `G`. If the coefficient of the class of `X` in
`D_G[A]` (read through the composition-factor map `factorMap`) is nonzero, then there are
an irreducible subquotient `Z` of `A` and a subset `I` such that `X` is a subquotient of
the normalized induction of the normalized Jacquet module `i_I (r_I Z)`. -/
def AlternatingConstituentExtractionStatement : Prop :=
  ∀ {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {ι : Type uI} [Fintype ι]
    (P M U : Finset ι → Subgroup G)
    (h : ∀ I, IsSemidirectDecomposition (P I) (M I) (U I))
    (hU : ∀ I, IsClosed (U I : Set G))
    (hfl : ∀ I, ParabolicFiniteLength.{uG, max uG uV} (h I) (hU I))
    (A : SmoothRep.{0, uG, max uG uV} ℂ G) (hA : A.HasFiniteLength)
    (X : SmoothRep.{0, uG, max uG uV} ℂ G) (hX : X.IsIrreducible),
    factorMap (alternatingOperator P M U h hU hfl
        (FiniteLengthGrothendieckGroup.ofRepresentation A hA)) (irreducibleIsoClass X hX) ≠ 0 →
      ∃ Z : SmoothRep.{0, uG, max uG uV} ℂ G, Z.IsIrreducible ∧ SmoothRep.IsSubquotient Z A ∧
        ∃ I : Finset ι,
          SmoothRep.IsSubquotient X ((inductionJacquetFunctor.{uG, uV} (h I) (hU I)).obj Z)

end Langlands.Aubert.General
