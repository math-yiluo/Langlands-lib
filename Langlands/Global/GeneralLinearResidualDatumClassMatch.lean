import Langlands.Global.GeneralLinearResidualDatumNormTwists
import Langlands.Automorphic.HeckeTwist.CuspidalSpectralTwist
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof

/-! # Matching the detecting datum to the given cuspidal classes -/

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


variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)

open Filter CuspidalPairFunctionalEquation
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke
local notation "N" => (a + 1)

/-- Twist each detecting realization by the norm power given by its height exponent. -/
def datumNormTwists {r : ℕ} {D : Fin r → ℕ} (T : ∀ i, CuspidalOperatorRealization F (D i))
    (s : Fin r → ℂ) (i : Fin r) : CuspidalOperatorRealization F (D i) :=
  (T i).heckeDeterminantTwist (HeckeCharacter.normPower F (s i))

theorem datumNormTwists_class_match {l : ℕ} {n : Fin l → ℕ}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    {r : ℕ} {D : Fin r → ℕ} {T : ∀ i, CuspidalOperatorRealization F (D i)}
    (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (T i)) (s : Fin r → ℂ)
    (he : ∀ᶠ p in cofinite, ∃ (hp : p ∉ (SpectralSystem.finiteSum (fun i => (R i).spectralSystem)).exceptional)
        (hq : ∀ j, p ∉ (Q j).exceptional),
        (∑ i, ((R i).spectralSystem.eigenvalues p
          (SpectralSystem.not_mem_exceptional (fun l => (R l).spectralSystem) p hp i) : Multiset ℂˣ)) =
        ∑ i, (Eigenvalues.scale ((HeckeCharacter.normPower F (s i)).finiteUniformizerValue p)
          ((Q i).spectralSystem.eigenvalues p (hq i)) : Multiset ℂˣ)) :
    ∃ e : Fin l ≃ Fin r, ∀ i,
      (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F) =
        ⟨D (e i), (datumNormTwists F T s (e i)).isoClass⟩ := by
  let c (i : Fin l) : PositiveRankCuspidalClass F := ⟨n i, (V i).isoClass⟩
  let d (i : Fin r) : PositiveRankCuspidalClass F := ⟨D i, (datumNormTwists F T s i).isoClass⟩
  let P (i) := (Q i).heckeDeterminantTwist (HeckeCharacter.normPower F (s i))
  let u (i : Fin l) : SpectralSystem (Langlands.Global.FinitePlace F) (c i).rank := (R i).spectralSystem
  let v (i : Fin r) : SpectralSystem (Langlands.Global.FinitePlace F) (d i).rank := (P i).spectralSystem
  refine Automorphic.Unramified.cuspidalSpectralRigidity.{0,0}.2.2 F l r c d u v
    (fun i => ⟨V i, R i, rfl, rfl⟩) (fun i => ⟨_, P i, rfl, rfl⟩) ?_
  filter_upwards [he] with p hp
  obtain ⟨_, _, heq⟩ := hp
  intro _ _
  exact congrArg (fun m : Multiset ℂˣ =>
    (m.map (fun w : ℂˣ => 1 - Polynomial.C (w : ℂ) * Polynomial.X)).prod) heq

/-- The detecting datum has the same number of blocks and, up to permutation and the
specified norm twists, the same cuspidal classes as the given presentation. -/
theorem exists_datumNormTwists_class_match
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F a} {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    {l : ℕ} {n : Fin l → ℕ} {hn : ∑ i, (n i + 1) = N}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    (hne : HasHigherPacketDetection F a W) :
    ∃ (r : ℕ) (D : Fin r → ℕ) (hD : ∑ i, (D i + 1) = N)
      (T : ∀ i, CuspidalOperatorRealization F (D i)) (x : U.Space)
      (φ : AdelicGL F N → ℂ) (h : (Fin r → ℝ) → ℂ)
      (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (T i)),
      let f := datumTranslatePairing F a D hD φ (j x) h
      3 ≤ r ∧ (∀ i, IsTrivialOnSplitCentre (T i)) ∧ IsCuspidalDatumSection D hD T φ ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ Continuous f ∧ f 0 ≠ 0 ∧
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) ∧
      ∃ s, HasDatumHeightExponent D f s ∧ ∃ e : Fin l ≃ Fin r, ∀ i,
        (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F) =
          ⟨D (e i), (datumNormTwists F T s (e i)).isoClass⟩ := by
  obtain ⟨r, D, hD, T, x, φ, h, Q, hr, hT, hφ, hh, hs, hc, hf0, hQ, s, hExp, he⟩ :=
    exists_datum_normPower_spectrum F a hj hW R hR hU hne
  exact ⟨r, D, hD, T, x, φ, h, Q, hr, hT, hφ, hh, hs, hc, hf0, hQ, s, hExp,
    datumNormTwists_class_match F R Q s he⟩

/-- A supplied datum of length at most two cannot occur with higher packet detection. -/
theorem not_higherPacketDetection_of_length_le_two
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F a} {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    {l : ℕ} {n : Fin l → ℕ} {hn : ∑ i, (n i + 1) = N}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    (hl : l ≤ 2) : ¬ HasHigherPacketDetection F a W := by
  intro hne
  obtain ⟨r, _, _, _, _, _, _, _, hr, _, _, _, _, _, _, _, _, _, e, _⟩ :=
    exists_datumNormTwists_class_match F a hj hW R hR hU hne
  have he : l = r := by simpa using Fintype.card_congr e
  omega

end Langlands.Global.GeneralLinearResidual
