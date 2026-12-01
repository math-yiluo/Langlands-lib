import Langlands.Automorphic.GeneralLinearCanonicalSummandRealizationStatement
import Langlands.Automorphic.GeneralLinearResidualSpehConstituentStatement

/-! # The cuspidal support of the residual spectrum of `GL_n` at the finite places

The residual spectrum theorem of Mœglin and Waldspurger, read through the cuspidal support at
the finite places. A noncuspidal irreducible closed subrepresentation `P` of canonical
`L²([GL_{r+1}])` is a Speh representation `(σ, m)` with `m > 1` and `m (d + 1) = r + 1`, for a
cuspidal `σ` of `GL_{d+1}` trivial on the positive split centre. The automorphic forms that
realize `P` are therefore a finite induced constituent (`Langlands.Global.IsFiniteInducedConstituent`)
of the cuspidal data `σ ‖det‖^{(m-1)/2}, …, σ ‖det‖^{(1-m)/2}`.

The module states the proposition and contains no proof. The paired Markdown gives the
sources. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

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

/-- **The cuspidal support of a noncuspidal discrete summand of `GL_n`** (Mœglin–Waldspurger
1989, Théorème and §II; Getz–Hahn, Theorems 10.7.1 and 10.8.1), at the finite places. Let
`F : Type` be a number field whose adele quotient is compact, `P` an irreducible closed
invariant subspace of canonical `L²([GL_{r+1}])` that is not contained in the full
almost-everywhere cuspidal subspace, and `(Q, j)` a realization of `P` by automorphic forms
(`IsCanonicalL2SummandRealization`). Then there are `m > 1` and `d` with `m (d + 1) = r + 1`, an
actual cuspidal realization `S` of `GL_{d+1}` trivial on the positive split centre, and a
spectral presentation `Q₀` of `S` with carrier universe `uV` and irreducible admissible finite
local components, such that `Q` is a finite induced constituent of the `m` twists of `Q₀` by
`spehBlockCharacter F m i`, `i : Fin m`. -/
def GeneralLinearResidualSpehCuspidalSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))),
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))) P →
    ¬ P ≤ canonicalFullAEL2CuspidalSubmodule F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
      centralSplitTorusCharacter parabolicDynamic
      (isConnectedReductive_generalLinear F (Fin (r + 1))) →
    ∀ (Q : IrreducibleOperatorSubquotient F r)
      (j : Q.Space →ₗ[ℂ] Lp ℂ 2 (canonicalMeasure F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))),
      IsCanonicalL2SummandRealization P Q j →
      ∃ (m d : ℕ) (hmd : ∑ _i : Fin m, (d + 1) = r + 1) (S : CuspidalOperatorRealization F d)
        (Q₀ : CuspidalSpectralPresentation.{0, uV} S) (h : HasIrreducibleAdmissibleComponents Q₀),
        1 < m ∧ CuspidalPairPoles.IsTrivialOnSplitCentre S ∧
          IsFiniteInducedConstituent (m := fun _ => d) hmd
            (fun i => Q₀.heckeDeterminantTwist (spehBlockCharacter F m i))
            (fun i => Q₀.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents
              (spehBlockCharacter F m i) h) Q

end Langlands.Automorphic.DiscreteHeckeIsolation
