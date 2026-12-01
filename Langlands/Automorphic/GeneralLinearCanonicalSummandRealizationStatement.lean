import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.Automorphic.IrreducibleOperatorSubquotient

/-! # Irreducible summands of canonical `L²([GL_{r+1}])` realized by automorphic forms

The `K`-finite vectors of an irreducible subrepresentation of `L²([G])` form an automorphic
representation (Getz–Hahn, Theorem 6.6.4), for automorphic forms in the convention of
Borel–Jacquet, §§4.1–4.2. On the canonical quotient `[GL_{r+1}]` this is expressed by an
irreducible automorphic operator subquotient with zero denominator whose forms have their
classes in the summand, densely.

The module defines the realization relation `IsCanonicalL2SummandRealization` and states the
existence of such realizations. It contains no proof. The paired Markdown gives the sources. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type) [Field F] [NumberField F] (n : ℕ)
    (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

/-- **Realization of an `L²` summand by automorphic forms.** The irreducible automorphic
operator subquotient `Q` of `GL_{r+1}` and the complex-linear map `j` from its space to
canonical `L²([GL_{r+1}])` realize the subspace `P` if

* the denominator of `Q` is zero, so that `Q` is an actual space of forms;
* `j` is injective;
* `j` sends the class of every form `f` of `Q` to the `L²` class of `f`
  (`IsCanonicalGeneralLinearFormClass`);
* the closure of the range of `j` is `P`;
* `j` intertwines the action of `GL_{r+1}(F_p)` on `Q` with `canonicalL2LocalAction F r p`, at
  every finite place `p`. -/
def IsCanonicalL2SummandRealization {F : Type} [Field F] [NumberField F] {r : ℕ}
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))))
    (Q : IrreducibleOperatorSubquotient F r)
    (j : Q.Space →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))) : Prop :=
  Q.subquotient.lower = ⊥ ∧
  Function.Injective j ∧
  (∀ f : Q.subquotient.upper.Space,
    IsCanonicalGeneralLinearFormClass F r (j (Q.subquotient.projection f))
      (Q.subquotient.upper.toContinuous f)) ∧
  (LinearMap.range j).topologicalClosure = P ∧
  ∀ (p : Langlands.Global.FinitePlace F) (g : FiniteLocalGL F (r + 1) p) (x : Q.Space),
    j (Q.subquotient.localRepresentation p g x) = canonicalL2LocalAction F r p g (j x)

/-- **Irreducible `L²` summands are realized by automorphic forms** (Getz–Hahn, Theorem 6.6.4,
on the canonical quotient `[GL_{r+1}]`, with the automorphic forms of Borel–Jacquet, §§4.1–4.2).
Let `F : Type` be a number field whose adele quotient is compact and `P` an irreducible closed
invariant subspace of canonical `L²([GL_{r+1}])`. Then there are an irreducible automorphic
operator subquotient `Q` of `GL_{r+1}` and a linear map `j` that realize `P` in the sense of
`IsCanonicalL2SummandRealization`. -/
def GeneralLinearCanonicalSummandRealizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))),
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))) P →
    ∃ (Q : IrreducibleOperatorSubquotient F r)
      (j : Q.Space →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))),
      IsCanonicalL2SummandRealization P Q j

end Langlands.Automorphic.DiscreteHeckeIsolation
