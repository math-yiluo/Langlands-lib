import Langlands.Global.GeneralLinearResidualIntervalHeightBound
import Langlands.Automorphic.RealizationEquivalenceTransport

/-! # Single-interval labels in the bound for translated packets -/

noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

/-- All the inducing blocks have one common positive-rank cuspidal class. -/
def HasCommonDatumClass {r : ℕ} {D : Fin r → ℕ} (T : ∀ i, CuspidalOperatorRealization F (D i)) : Prop :=
  ∀ i j, (⟨D i, (T i).isoClass⟩ : PositiveRankCuspidalClass F) = ⟨D j, (T j).isoClass⟩

private theorem twist_common_class {a b : ℕ} (S : CuspidalOperatorRealization F a)
    (T : CuspidalOperatorRealization F b) (χ : HeckeCharacter F)
    (h : (⟨a, S.isoClass⟩ : PositiveRankCuspidalClass F) = ⟨b, T.isoClass⟩) :
    (⟨a, (S.heckeDeterminantTwist χ).isoClass⟩ : PositiveRankCuspidalClass F) =
      ⟨b, (T.heckeDeterminantTwist χ).isoClass⟩ := by
  have hab : a = b := congrArg PositiveRankCuspidalClass.rankIndex h
  subst b
  apply (PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff _ _).mpr
  exact OperatorRealization.nonempty_equivalence_heckeDeterminantTwist
    (S := S.realization) (T := T.realization) χ
    ((PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff S T).mp h)

theorem HasCommonDatumClass.speh {r : ℕ} {D : Fin r → ℕ}
    {T : ∀ i, CuspidalOperatorRealization F (D i)} (h : HasCommonDatumClass F T)
    (hr : 1 < r) (ht : ∀ i, IsTrivialOnSplitCentre (T i)) (e : Equiv.Perm (Fin r)) :
    HasResidualSpehShape F D (datumNormTwists F T (fun i => (intervalExponent r (e i) : ℂ))) := by
  let j : Fin r := ⟨0, by omega⟩
  refine ⟨r, D j, T j, hr, ht j, ?_⟩
  let c (i : Fin r) : PositiveRankCuspidalClass F :=
    ⟨D j, ((T j).heckeDeterminantTwist (spehBlockCharacter F r i)).isoClass⟩
  have he : (fun i => (⟨D i, (datumNormTwists F T (fun l => (intervalExponent r (e l) : ℂ)) i).isoClass⟩ :
      PositiveRankCuspidalClass F)) = c ∘ e := by
    funext i
    have hc : HeckeCharacter.normPower F (intervalExponent r (e i) : ℂ) =
        spehBlockCharacter F r (e i) := by
      simp [spehBlockCharacter, intervalExponent]
    simp only [datumNormTwists, hc, Function.comp_apply, c]
    exact twist_common_class F (T i) (T j) _ (h i j)
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The packet Gram estimate on interval centres with one-interval contributions
restricted to a repeated inducing class. -/
def HasHigherDatumIntervalBounds (a : ℕ) : Prop :=
  ∀ (r : ℕ) (D : Fin r → ℕ) (hD : ∑ i, (D i + 1) = a + 1)
    (T : ∀ i, CuspidalOperatorRealization F (D i)), 3 ≤ r →
    ∀ (hT : ∀ i, IsTrivialOnSplitCentre (T i)) (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (T i)),
    (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
    ∀ (φ : AdelicGL F (a + 1) → ℂ) (hφ : IsCuspidalDatumSection D hD T φ)
      (k : (Fin r → ℝ) → ℂ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (ht : HasCompactSupport k),
      HasIntervalHeightBound (projectedDatumPacket F a D hD hT hφ hk ht)
        (HasCommonDatumClass F T)

theorem HasHigherDatumIntervalBounds.majorants {a : ℕ} (h : HasHigherDatumIntervalBounds F a) :
    HasHigherDatumGramMajorants F a := by
  intro r D hD T hr hT Q hQ φ hφ k hk ht
  apply (h r D hD T hr hT Q hQ φ hφ k hk ht).majorant
  intro ha e
  exact ha.speh F (by omega) hT e

theorem residualSpehDatum_of_datumIntervalBounds
    (hc : ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)],
      HasEqualPairContinuation F)
    (hg : ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (a : ℕ),
      HasHigherDatumIntervalBounds F a) : GeneralLinearResidualSpehDatumStatement :=
  residualSpehDatum_of_datumGramMajorants hc fun K _ _ _ a => (hg K a).majorants K

end Langlands.Global.GeneralLinearResidual
