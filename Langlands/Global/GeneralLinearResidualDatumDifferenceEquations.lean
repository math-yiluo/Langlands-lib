import Langlands.Global.GeneralLinearResidualDatumPlaneSpectrum
import Langlands.Global.PrimitiveAdelicBounded

/-! # Simultaneous height difference equations for one nonzero packet pairing -/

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
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke
open CompletionPadic (padicField)
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
open AdelicBlockDeterminantCharacter AdelicBlockParabolic PrimitiveAdelicHeight
open Filter CuspidalPairFunctionalEquation
open StandardParabolicFamily GeneralLinearStandardFamily
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)

omit [CompactSpace (AdeleQuotient F)] in
private theorem exists_log_det (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ∃ g : AdelicGL F n, Real.log ((determinantNorm F n g : NNReal) : ℝ) = x := by
  refine ⟨AdelicGL.scalar F n (PositiveRealIdeles.full F
    (scalarRoot F (PositiveRealTorus.expUnit (x / n)))), ?_⟩
  rw [determinantNorm_scalar, absoluteValue_scalarRoot, Units.val_pow_eq_pow_val, NNReal.coe_pow,
    PositiveRealTorus.coe_expUnit, Real.log_pow, Real.log_exp, mul_div_cancel₀ _ (by positivity)]

omit [CompactSpace (AdeleQuotient F)] in
theorem surjective_datumHeight : Function.Surjective (cuspidalDatumHeight (F := F) d hd) := by
  intro x
  let B := cuspidalDatumShape d hd
  choose y hy using fun j : Fin B.length => exists_log_det F (B.size j) (B.positive j) (x j)
  let p : Full F B := B.leviInParabolic (Adeles F) y
  refine ⟨p.val * 1, ?_⟩
  rw [cuspidalDatumHeight_of_mul d hd p 1 (one_mem _)]
  funext j
  change Real.log ((blockDeterminantNorm F B j (B.leviProjection (Adeles F)
    (B.leviInParabolic (Adeles F) y)) : NNReal) : ℝ) = _
  rw [B.leviProjection_section]
  exact hy j

/-- The height shift of one Satake entry in block `j`, after projection
along the centre. -/
def datumHeckeShift (v : Langlands.Global.FinitePlace F) (j : Fin b) : Fin b → ℝ :=
  Real.log ((padicField v).canonicalTopologicalData.residueCardinality : ℝ) •
    cuspidalDatumCentreProjection d (Pi.single j 1)

omit [CompactSpace (AdeleQuotient F)] in
theorem IsDatumPacketContour.exists_displacements {ψ : AdelicGL F N → ℂ} {m : ℕ}
    {e : (Fin m → ℝ) →ₗ[ℝ] RealCharacterParameter F
      (StandardParabolicFamily.P (family F N)
        (blockIndex F N (cuspidalDatumShape d hd)))}
    {Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ)} {σ : Fin m → ℝ}
    (hc : IsDatumPacketContour F a d hd ψ e Φ σ) :
    ∃ M : (Fin b → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m), (∀ g,
      M (cuspidalDatumHeight d hd (adelicHomeomorph F N g)) =
        (isIwasawaCompact_p F N
          (blockIndex F N (cuspidalDatumShape d hd))).mellinHeightCoordinates e g) ∧
      ∀ p j, Φ (datumBlockDisplacement p M j) = datumHeckeShift F d p j := by
  obtain ⟨M, hM, -⟩ := hc.exists_heightMap F a d hd
  refine ⟨M, hM, fun p j => ?_⟩
  obtain ⟨g, hg⟩ := surjective_datumHeight F a d hd (Pi.single j 1)
  obtain ⟨g, rfl⟩ := (adelicHomeomorph F N).surjective g
  rw [datumBlockDisplacement, datumHeckeShift, map_smul, ← hg, hM, hc.2.2.1]

set_option maxHeartbeats 4500000 in
/-- A fixed nonzero packet pairing satisfies all good-place standard Hecke
difference equations for the given constituent and the detecting datum. -/
theorem exists_datumProfilePairing_differenceEquations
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
      (φ : AdelicGL F N → ℂ) (f : (Fin r → ℝ) → ℂ)
      (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (T i)),
      3 ≤ r ∧ (∀ i, IsTrivialOnSplitCentre (T i)) ∧ IsCuspidalDatumSection D hD T φ ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ datumProfilePairing F a D hD φ (j x) f ≠ 0 ∧
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) ∧
      ∀ᶠ p in cofinite, ∃ (hp : p ∉ (SpectralSystem.finiteSum (fun i => (R i).spectralSystem)).exceptional)
        (α : Eigenvalues N) (hq : ∀ j, p ∉ (Q j).exceptional) (u : ∀ j, Fin (D j + 1) → ℂˣ),
        (α : Multiset ℂˣ) = ∑ i, ((R i).spectralSystem.eigenvalues p
          (SpectralSystem.not_mem_exceptional (fun l => (R l).spectralSystem) p hp i) : Multiset ℂˣ) ∧
        (∀ l, Eigenvalues.ofTuple (u l) = (Q l).spectralSystem.eigenvalues p (hq l)) ∧
        ∀ (i : Fin (a + 2)) (g : (Fin r → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
          datumProfilePairing F a D hD φ (j x)
            (heightHeckeProfile (fun l : (Σ j, Fin (D j + 1)) => u l.1 l.2) (padicField p) α
              (fun l => datumHeckeShift F D p l.1) i g) = 0 := by
  obtain ⟨r, D, hD, T, x, φ, f, s, E, Ψ, τ, hr, hT, hφ, hf, hs, hne', hc, hrel⟩ :=
    exists_datumProfilePairing_heckeRelations F a hj hW R hR hU hne
  have hpres (i : Fin r) :
      ∃ Q : CuspidalSpectralPresentation.{0,0} (T i), HasIrreducibleAdmissibleComponents Q :=
    (cuspidalIrreducibleAdmissibleFiniteSliceExistence F (D i) (T i)).elim fun A hA =>
      (T i).exists_presentation_of_finiteSlice A hA.1 hA.2
  choose Q hQ using hpres
  obtain ⟨M, hM, hY⟩ := hc.exists_displacements F a D hD
  refine ⟨r, D, hD, T, x, φ, f, Q, hr, hT, hφ, hf, hs, hne', hQ, ?_⟩
  filter_upwards [hrel, eventually_datumContourSpectrum F a D hD M hM Q hQ hφ] with p hp hq
  obtain ⟨hp, α, ha, he⟩ := hp
  obtain ⟨hq, u, hu, he'⟩ := hq
  refine ⟨hp, α, hq, u, ha, hu, ?_⟩
  have heq := he (Σ j, Fin (D j + 1)) (fun l => u l.1 l.2) (datumIndex_card a D hD)
    (fun l => datumBlockDisplacement p M l.1) (he' τ)
  simpa only [Function.comp_def, hY] using heq

end Langlands.Global.GeneralLinearResidual
