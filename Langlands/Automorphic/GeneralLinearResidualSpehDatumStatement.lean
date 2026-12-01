import Langlands.Automorphic.GeneralLinearResidualSpehCuspidalSupportStatement

/-! # The cuspidal data of the residual spectrum of `GL_n` are of Speh type

Mœglin and Waldspurger show that every noncuspidal discrete summand of `GL_n` is a residual
Speh representation: for a cuspidal `σ` and `m > 1`, its local components are quotients of the
representations induced from `σ_v ‖det‖^{(m-1)/2} ⊗ ⋯ ⊗ σ_v ‖det‖^{(1-m)/2}`. Combined with the
uniqueness of the cuspidal support (Jacquet–Shalika), and read through the cuspidal support at
the finite places, this says the following. Let `P` be a noncuspidal irreducible closed
subrepresentation of canonical `L²([GL_{r+1}])` and `Q` a realization of `P` by automorphic
forms. If `Q` is a finite induced constituent (`Langlands.Global.IsFiniteInducedConstituent`)
of cuspidal data `T i`, then the multiset of the classes of the `T i` is the multiset of the
classes of `σ ‖det‖^{(m-1)/2}, …, σ ‖det‖^{(1-m)/2}`. Here `m > 1` and `σ` is a cuspidal
realization of `GL_{d+1}` trivial on the positive split centre.

The module states this proposition, `GeneralLinearResidualSpehDatumStatement`, and the
implication `GeneralLinearResidualSpehCuspidalSupportReductionStatement` from it to
`GeneralLinearResidualSpehCuspidalSupportStatement`. It contains no proof. The paired Markdown
gives the sources. -/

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

/-- **The cuspidal data of a noncuspidal discrete summand of `GL_n` are of Speh type**
(Mœglin–Waldspurger 1989, Théorème (ii), §II.3 and Section III; Getz–Hahn, Theorem 10.8.1),
combined with the uniqueness of the cuspidal support (Jacquet–Shalika 1981, Theorem (4.4)), at
the finite places. Let `F : Type` be a number field whose adele quotient is compact, `P` an
irreducible closed invariant subspace of canonical `L²([GL_{r+1}])` that is not contained in the
full almost-everywhere cuspidal subspace, and `(Q, j)` a realization of `P` by automorphic forms
(`IsCanonicalL2SummandRealization`). Let `Q` be a finite induced constituent of actual cuspidal
realizations `T i` of `GL_{n i + 1}`, `i : Fin k`, read through spectral presentations `T₀ i`
with irreducible admissible finite local components. Then there are `m > 1`, `d` and an actual
cuspidal realization `S` of `GL_{d+1}` trivial on the positive split centre such that the
positive-rank cuspidal classes `⟨n i, [T i]⟩`, counted with multiplicity, are the classes
`⟨d, [S ⊗ spehBlockCharacter F m i]⟩`, `i : Fin m`. -/
def GeneralLinearResidualSpehDatumStatement : Prop :=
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
      ∀ (k : ℕ) (n : Fin k → ℕ) (hn : ∑ i, (n i + 1) = r + 1)
        (T : ∀ i, CuspidalOperatorRealization F (n i))
        (T₀ : ∀ i, CuspidalSpectralPresentation.{0, 0} (T i))
        (h : ∀ i, HasIrreducibleAdmissibleComponents (T₀ i)),
        IsFiniteInducedConstituent hn T₀ h Q →
        ∃ (m d : ℕ) (S : CuspidalOperatorRealization F d),
          1 < m ∧ CuspidalPairPoles.IsTrivialOnSplitCentre S ∧
            Finset.univ.val.map
                (fun i => (⟨n i, (T i).isoClass⟩ : PositiveRankCuspidalClass F)) =
              Finset.univ.val.map (fun i : Fin m =>
                (⟨d, (S.heckeDeterminantTwist (spehBlockCharacter F m i)).isoClass⟩ :
                  PositiveRankCuspidalClass F))

/-- The Speh shape of the cuspidal data of the noncuspidal discrete summands
(`GeneralLinearResidualSpehDatumStatement`) implies the cuspidal support of the residual
spectrum at the finite places in the Speh order
(`GeneralLinearResidualSpehCuspidalSupportStatement.{uV}`), at every carrier universe `uV`. -/
def GeneralLinearResidualSpehCuspidalSupportReductionStatement : Prop :=
  GeneralLinearResidualSpehDatumStatement → GeneralLinearResidualSpehCuspidalSupportStatement.{uV}

end Langlands.Automorphic.DiscreteHeckeIsolation
