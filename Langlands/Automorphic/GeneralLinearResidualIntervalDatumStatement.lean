import Langlands.Automorphic.GeneralLinearResidualSpehDatumExistenceStatement
import Langlands.Global.GeneralLinearResidualIntervalParameters

/-! # Finite-place cuspidal data from a one-point interval contribution

In Mœglin–Waldspurger §II.3 a discrete summand comes from a contribution with a
one-point parameter slice. Each interval contributes the twists of a single normalized
cuspidal realization by the determinant parameters of that interval. -/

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

open GeneralLinearResidual

/-- The interval decomposition of the noncuspidal discrete spectrum, read as a
finite-place constituent assertion for the realization of each summand. The block indices
are the disjoint union of the positions in the intervals of a one-point contribution. -/
def GeneralLinearResidualIntervalDatumStatement : Prop :=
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
        (h : ∀ i, HasIrreducibleAdmissibleComponents (T₀ i))
        (l : ℕ) (m d : Fin l → ℕ) (s : IntervalParameterSlice m (fun i => d i + 1))
        (e : Fin k ≃ Σ i, Fin (m i)) (S : ∀ i, CuspidalOperatorRealization F (d i)),
        IsFiniteInducedConstituent hn T₀ h Q ∧
          0 < l ∧ (∀ i, 0 < m i) ∧ Subsingleton (IntervalParameterSlice m (fun i => d i + 1)) ∧
          (∀ i, CuspidalPairPoles.IsTrivialOnSplitCentre (S i)) ∧
          ∀ j, (⟨n j, (T j).isoClass⟩ : PositiveRankCuspidalClass F) =
            ⟨d (e j).1, ((S (e j).1).heckeDeterminantTwist
              (HeckeCharacter.normPower F (s.val (e j).1 (e j).2))).isoClass⟩

/-- A one-point interval contribution supplies one finite-place Speh datum. -/
def GeneralLinearResidualIntervalDatumReductionStatement : Prop :=
  GeneralLinearResidualIntervalDatumStatement → GeneralLinearResidualSpehDatumExistenceStatement

end Langlands.Automorphic.DiscreteHeckeIsolation
