import Langlands.Automorphic.GeneralLinearResidualSpehDatumStatement

/-! # One finite-place cuspidal datum of Speh type for the residual spectrum of `GL_n`

Mœglin and Waldspurger show that every noncuspidal discrete summand of `GL_n` is a residual
Speh representation `J(σ, m)` with `m > 1`, whose local component at every place `v` is a
quotient of the representation induced from `σ_v ‖det‖^{(m-1)/2} ⊗ ⋯ ⊗ σ_v ‖det‖^{(1-m)/2}`.
Read at the finite places, this gives one finite-place cuspidal datum of Speh type for a
realization of the summand by automorphic forms.

The module states this existence form, `GeneralLinearResidualSpehDatumExistenceStatement`, and
the implication `GeneralLinearResidualSpehDatumExistenceReductionStatement` from it to
`GeneralLinearResidualSpehDatumStatement`, the form for every finite-place cuspidal datum.
The paired Markdown gives the sources. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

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

/-- **A noncuspidal discrete summand of `GL_n` has a finite-place cuspidal datum of Speh type**
(Mœglin–Waldspurger 1989, Théorème (ii) and §II.3, and Getz–Hahn, Theorem 10.8.1), at the
finite places. Let `F : Type` be a number field whose additive adele quotient is compact,
`P` an irreducible closed invariant subspace of canonical `L²([GL_{r+1}])` with a vector outside
the full almost-everywhere cuspidal subspace, and `(Q, j)` a realization of `P` by automorphic forms
(`IsCanonicalL2SummandRealization`). Then `Q` is a finite induced constituent of some actual
cuspidal realizations `T i` of `GL_{n i + 1}`, `i : Fin k`, read through spectral presentations
`T₀ i` of universe `.{0, 0}` with irreducible admissible finite local components, and there are
`m > 1`, `d` and an actual cuspidal realization `S` of `GL_{d+1}` trivial on the positive split
centre such that the positive-rank cuspidal classes `⟨n i, [T i]⟩`, counted with multiplicity,
are the classes `⟨d, [S ⊗ spehBlockCharacter F m i]⟩`, `i : Fin m`. -/
def GeneralLinearResidualSpehDatumExistenceStatement : Prop :=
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
      ∃ (k : ℕ) (n : Fin k → ℕ) (hn : ∑ i, (n i + 1) = r + 1)
        (T : ∀ i, CuspidalOperatorRealization F (n i))
        (T₀ : ∀ i, CuspidalSpectralPresentation.{0, 0} (T i))
        (h : ∀ i, HasIrreducibleAdmissibleComponents (T₀ i)),
        IsFiniteInducedConstituent hn T₀ h Q ∧
          ∃ (m d : ℕ) (S : CuspidalOperatorRealization F d),
            1 < m ∧ CuspidalPairPoles.IsTrivialOnSplitCentre S ∧
              Finset.univ.val.map
                  (fun i => (⟨n i, (T i).isoClass⟩ : PositiveRankCuspidalClass F)) =
                Finset.univ.val.map (fun i : Fin m =>
                  (⟨d, (S.heckeDeterminantTwist (spehBlockCharacter F m i)).isoClass⟩ :
                    PositiveRankCuspidalClass F))

/-- One finite-place cuspidal datum of Speh type for every realization of a noncuspidal
discrete summand (`GeneralLinearResidualSpehDatumExistenceStatement`) implies that every
finite-place cuspidal datum of such a realization is of Speh type
(`GeneralLinearResidualSpehDatumStatement`). -/
def GeneralLinearResidualSpehDatumExistenceReductionStatement : Prop :=
  GeneralLinearResidualSpehDatumExistenceStatement → GeneralLinearResidualSpehDatumStatement

end Langlands.Automorphic.DiscreteHeckeIsolation
