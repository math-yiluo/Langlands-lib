import Langlands.Automorphic.GeneralLinearBlockLeviPairingDetection
import Langlands.Automorphic.GeneralLinearCuspidalDatumContinuousPairingSeparation
import Langlands.Global.AdelicConstantTermDirectionalGrowth
import Langlands.Global.AdelicCuspidalLeviSliceLp

/-! # Cuspidal-datum pairing detection for smooth inputs -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  GeneralLinearStandardFamily StandardParabolicFamily RepresentationGrowth LeftCosetSpace

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin (k + 1) → ℕ) (hd : ∑ i, (d i + 1) = n)

local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "hs" => (hG).smoothDimension_spec
local notation "rho" => MatrixRepresentation.standard (Fin n) (CommRingCat.of F)
local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "fam" => family F n
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "p" => (fam).p J
local notation "l" => (fam).l J
local notation "U" => (fam).U J
local notation "j" => (fam).iU J ≫ p
local notation "ΓP" => parabolicQuotientSubgroup F p ((fam).iU J) l
local notation "Λ" => parabolicRationalNormOneSubgroup p
local notation "D" => fundamentalDomain Λ (isDiscrete_parabolicRationalNormOneSubgroup p)
local notation "CF" => Langlands.Automorphic.GroupSchemeFunctions.ContinuousRationalFunctions F G
local notation "ct[" f "]" => (fam).constantTerm J (evaluate F G f)
local notation "W" => smoothModel F ((hG).smoothDimension)

private local instance (s : ℕ) : IsAffine (groupScheme (Fin s) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin s) _

private local instance (s : ℕ) : LocallyOfFiniteType (groupScheme (Fin s) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin s)).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- Compact-profile cuspidal-datum tests detect a relatively cuspidal block
constant term of a smooth input with one growth exponent for its derivatives. -/
def GeneralLinearCuspidalDatumSmoothPairingDetectionStatement : Prop :=
  0 < n → ∀ f : CF, IsAdelicSmoothFunction F G (evaluate F G f) →
    (fam).IsCuspidalAlong J ct[f] →
    ∀ R : ℝ, 0 ≤ R →
      (∀ s : List W, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A,
        ‖adelicIteratedDirectionalValue hs s (evaluate F G f) x‖ ≤
          C * adelicHeight F G rho x ^ R) →
      (∀ (S : ∀ i, CuspidalOperatorRealization F (d i)),
        (∀ i, CuspidalPairPoles.IsTrivialOnSplitCentre (S i)) →
        ∀ (φ : AdelicGL F n → ℂ) (h₀ : (Fin (k + 1) → ℝ) → ℂ),
          IsCuspidalDatumSection d hd S φ → ContDiff ℝ (⊤ : ℕ∞) h₀ → HasCompactSupport h₀ →
          let test (g : A₁) := starRingEnd ℂ (cuspidalDatumProfileSection d hd φ h₀ g.val) * ct[f] g.val
          IntegrableOn test D Measure.haar ∧ ∫ g in D, test g ∂Measure.haar = 0) →
      (fun x : A₁ => ct[f] x.val) =ᵐ[(Measure.haar : Measure A₁)] 0

theorem generalLinearCuspidalDatumSmoothPairingDetection :
    GeneralLinearCuspidalDatumSmoothPairingDetectionStatement F d hd := by
  intro hn f hf hCusp R hR hGrowth hTest
  let g := evaluate F G f
  let ct := ct[f]
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let radical := (fam).isUnipotentRadical J
  let : IsClosedImmersion (j).hom.hom.left := inferInstanceAs
    (IsClosedImmersion ((fam).iU J ≫ (fam).p J).hom.hom.left)
  have hgRat (x : A) (hx : x ∈ rationalSubgroup F G) (y : A) : g (x * y) = g y := by
    obtain ⟨q, rfl⟩ := hx
    exact f.val.property q y
  have hRat (q : RationalGroupPoints F U) (x : A) : g (map F U G j (rational F U q) * x) = g x :=
    hgRat _ (rationalImage_le_rationalSubgroup j ⟨q, rfl⟩) _
  obtain ⟨_, hRatCT, hUnipCT⟩ := inducingConstantTermCovariance p ((fam).iU J) radical g hf.1
    (fun x hx y => hgRat x (rationalImage_le_rationalSubgroup p hx) y)
  have hInv : IsLeftInvariantUnder F G ΓP ct := by
    have hle : ΓP ≤ scalarLeftStabilizer ct := by
      apply sup_le
      · exact fun x hx y => hUnipCT x hx y
      · rintro _ ⟨m, rfl⟩ y
        exact hRatCT _ (rationalImage_comp_le l p ⟨m, rfl⟩) y
    exact fun x hx y => hle hx y
  obtain ⟨hg, hS, L, hLo, hL⟩ := hf
  have hslices (b : FiniteAdelicGroupPoints F G) :
      ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun x : InfiniteAdelicGroupPoints F G => g (pair F G x b)) :=
    (isPlotSmooth_iff_contMDiff F G hs _).mp (hS b)
  have hGrowFamily (s : List W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (_ : Unit) (x : A),
      ‖adelicIteratedDirectionalValue hs s g x‖ ≤ C * adelicHeight F G rho x ^ R * 1 := by
    obtain ⟨C, hC, h⟩ := hGrowth s
    exact ⟨C, hC, fun _ x => by simpa only [mul_one] using h x⟩
  obtain ⟨hCTc, hCTs, hCTL, _, hCTBound⟩ :=
    adelicConstantTermDirectionalGrowth j hs rho radical.1.smooth radical.1.connectedSpace
      radical.1.isUnipotent hn L hLo Unit (fun _ => g) (fun _ => 1) (fun _ => zero_le_one)
      (fun _ => hg) (fun _ => hslices) (fun _ => hRat) (fun _ => hL) R hR hGrowFamily
  have hCTSmooth : IsAdelicSmoothFunction F G ct :=
    ⟨hCTc (), fun b => (isPlotSmooth_iff_contMDiff F G hs _).mpr (hCTs () b), L, hLo, hCTL ()⟩
  have hCTGrowth (s : List W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A,
      ‖adelicIteratedDirectionalValue hs s ct x‖ ≤ C * adelicHeight F G rho x ^ R := by
    obtain ⟨C, hC, h⟩ := hCTBound s
    exact ⟨C, hC, fun x => by
      simpa only [ct, StandardParabolicFamily.constantTerm, mul_one] using h () x⟩
  have hModerate : HasModerateGrowthFunction F G rho ct := by
    obtain ⟨C, hC, h⟩ := hCTGrowth []
    exact (hasModerateGrowthFunction_iff_hasHeightGrowth hn ct).mpr ⟨C, R, hC, hR, h⟩
  apply generalLinearBlockLeviPairingDetection F d hd ct hCTSmooth.1 hInv hCusp
  · intro b u
    exact (fam).adelicCuspidalLeviSliceLp J hs rho hn ct hCTSmooth hInv hCusp R hR hCTGrowth _ 2
  · intro S hS v b u
    exact generalLinearCuspidalDatumContinuousPairingSeparation d hd S hn hS f hModerate
      (hTest S hS) v b u

end Langlands.Automorphic.DiscreteHeckeIsolation
