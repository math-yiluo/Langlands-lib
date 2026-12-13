import Langlands.Analysis.Meromorphic.CompactTestJetCurry
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceUpperLift
import Langlands.Covering.KazhdanPatterson.KPRealCoveredCorootCovariance
import Langlands.Covering.KazhdanPatterson.KPRealCotangentJetNormalization
import Langlands.Covering.KazhdanPatterson.KPRealQuarterTurnIntertwining
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentLanding

/-! # The real covered intertwining step on right-variable jets -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.KazhdanPatterson

open KTheory NumberField Set _root_.MeasureTheory TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
open Langlands.Archimedean.RealSwapLandingRankOne (cotan)
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GeneralLinear.PositiveSpherical Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean (continuous_transvectionUnits)
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal) (χ : HeckeCharacter K)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" => (Fin (m + 1) → ℂ)
local notation "M" => kpPowerCenterPreimage D c
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v)
local notation "Jet" => compactTestJetSpace (F := ℂ)

set_option maxHeartbeats 800000 in
/-- The lifted cotangent chart expresses a length-additive real Weyl integral through
angular evaluations of the shorter integral. -/
def KPRealCoveredCotangentStepStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots n K).Nonempty → IsCoveringMap p → ∀ (hA : ∀ a : A, a ^ n = 1),
  let W := (Pᵥ).coveredFactor p
  let q := (Pᵥ).coveredFactorProjection p
  let ι := W.subtype
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let L := (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)
    q ((Pᵥ).coveredFactorProjection_surjective p hsurj) ((Pᵥ).coveredFactorProjection_ker_le_center p hc)
    ((Pᵥ).coveredFactorProjection_ker_pow p hk)).default.val
  let I := kpCoveredLocalIntertwiningIntegral volume L ι
  ∀ (s : Equiv.Perm (Fin (m + 1))) {i j : Fin (m + 1)}, ∀ (_hij : j.val = i.val + 1),
    permutationInversionCount (m + 1) (simpleReflection i j * s) =
      permutationInversionCount (m + 1) (simpleReflection i j) + permutationInversionCount (m + 1) s →
    ∀ (b₁ b₂ : W), q b₁ = (permutation (m + 1) ℝ (simpleReflection i j))⁻¹ →
    q b₂ = (permutation (m + 1) ℝ s)⁻¹ →
    ∀ (ω : M →* ℂˣ), IsKPRootPowerHeckeCharacter D c ω (s.symm i) (s.symm j) χ →
    ∃ k : ℝ → W, Continuous k ∧ k 0 = 1 ∧
      (∀ t, q (k t) = blockRotation (m + 1) i t) ∧
      (∀ x y, k (x + y) = k x * k y) ∧
      ∀ (ν : V) (f : E → ℂ),
        IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
          (kpEisensteinTwist D c ν ω) f →
        (∀ u g, f (ι (L u) * g) = f g) →
        (∀ (a : Equiv.Perm (Fin (m + 1))) (b : W), q b = (permutation (m + 1) ℝ a)⁻¹ →
          ∀ g, Integrable (kpCoveredLocalIntertwiningIntegrand L ι a b f g)
            (Measure.pi fun _ : InversionRoot a => volume)) →
        let z := (dᵥ).exponent / (n : ℂ) + (ν (s.symm i) - ν (s.symm j))
        let d := (k (Real.pi / 2))⁻¹ * b₁
        (∀ g, I (simpleReflection i j * s) (b₂ * b₁) f g =
          ∫ t : ℝ, cotangentMellinWeight z t * I s b₂ f (ι (k (cotangentAngle t) * d) * g)) ∧
        ((dᵥ).parity ≠ 0 → ∀ g, I s b₂ f g + I s b₂ f (ι (k Real.pi) * g) = 0) ∧
        (n = 1 → ∀ g, I s b₂ f (ι (k Real.pi) * g) = (-1 : ℂ) ^ (dᵥ).parity.val * I s b₂ f g)

set_option maxHeartbeats 2300000 in
theorem kpRealCoveredCotangentStep : KPRealCoveredCotangentStepStatement D c hv χ U := by
  intro hζ hp hA W q ι hsurj hc hk L I s i j hij hlen b₁ b₂ hb₁ hb₂ ω hχ
  let P := (Pᵥ)
  let hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let hq := P.coveredFactorProjection_surjective p hsurj
  let hcW := P.coveredFactorProjection_ker_le_center p hc
  let hkW := P.coveredFactorProjection_ker_pow p hk
  let L₀ := (glUpperUnipotentSplitting n hn q hq hcW hkW).default
  let u := kpRealSimpleRoot hij.symm
  let x (t : ℝ) : W := L (u t)
  have hι (a : W) : p (ι a) = P.inclusion (m + 1) (q a) :=
    (P.inclusion_coveredFactorProjection p a).symm
  have hPc : Continuous (P.inclusion (m + 1)) :=
    continuous_subtype_val.comp P.inclusionHomeomorph.continuous
  have hPu : Continuous (P.upperUnipotentInclusion (r := m + 1)) :=
    (hPc.comp continuous_subtype_val).subtype_mk _
  have hLc : Continuous (fun u => ι (L u)) := by
    change Continuous (ι.comp L)
    rw [kpArchimedeanPlaceUpperLift P p n (NeZero.pos n) hsurj hc hk]
    exact (continuous_borelUnipotentSplitting (NeZero.pos n) hc hk hsurj hp.isLocalHomeomorph).comp hPu
  have huc : Continuous u := by
    apply Continuous.subtype_mk
    exact continuous_transvectionUnits (ne_of_succ hij.symm)
  have hxc : Continuous x := by
    change Continuous (fun t => (⟨ι (L (u t)), (L (u t)).property⟩ : W))
    exact (hLc.comp huc).subtype_mk _
  have hx₀ : x 0 = 1 := by
    have hu₀ : u 0 = 1 := by
      apply Subtype.ext
      apply Units.ext
      simp [u, kpRealSimpleRoot, PositiveSpherical.transvectionUnit, Matrix.transvection]
    change L (u 0) = 1
    rw [hu₀, map_one]
  have hxq (t : ℝ) : q (x t) = Matrix.GeneralLinearGroup.transvection i j (ne_of_succ hij.symm) t :=
    L₀.property (u t)
  obtain ⟨k, a, hkcont, hk₀, hkq, hkadd, _, ha₀, haq, haadd, hchart⟩ :=
    kpRealRankOneAngleLift (m + 1) hij W q (P.isCoveringMap_component_comap hp) x hxc hx₀ hxq
  refine ⟨k, hkcont, hk₀, hkq, hkadd, ?_⟩
  intro ν f hf hU hInt z d
  obtain ⟨hUpper, hPos, hSign⟩ :=
    kpRealCoveredCorootCovarianceWithSign D c hv χ U hn hq hcW hkW ι hζ hA hι
      ω ν f hf hU hInt s b₂ hb₂ i j hij hχ
  have hOdd := (kpRealCoveredCorootCovariance D c hv χ U hn hq hcW hkW ι hζ hA hι
    ω ν f hf hU hInt s b₂ hb₂ i j hij hχ).2.2
  let G := I s b₂ f
  refine ⟨?_, hOdd (k Real.pi) (hkq Real.pi), hSign (k Real.pi) (hkq Real.pi)⟩
  intro g
  let g' := ι d * g
  have hpoint (t : ℝ) :
      G (ι (k (Real.pi / 2)) * ι (L (u t)) * g') =
        cotangentMellinWeight z t * G (ι (k (cotangentAngle t)) * g') := by
    let θ := cotangentAngle t
    have hθ : θ ∈ Ioo 0 Real.pi := cotangentAngle_mem_Ioo t
    have hfac := congrArg ι (hchart θ hθ)
    rw [cotan_cotangentAngle] at hfac
    simp only [map_mul] at hfac
    have hupper (t : ℝ) (g : E) : G (ι (x t) * g) = G g := hUpper (u t) g
    have hpositive (t : ℝ) (g : E) :
        G (ι (a t) * g) = Complex.exp ((z + 1) * (t : ℂ)) * G g := hPos a ha₀ haadd haq t g
    rw [hfac, mul_assoc, hupper, mul_assoc, hpositive]
    apply congrArg (· * G (ι (k θ) * g'))
    have hsin := Real.sin_pos_of_mem_Ioo hθ
    change Complex.exp ((z + 1) * (Real.log (Real.sin θ) : ℂ)) =
      (Real.sin θ : ℂ) ^ (z + 1)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hsin.ne'), ← Complex.ofReal_log hsin.le, mul_comm]
  have hb : q (b₂ * b₁) = (permutation (m + 1) ℝ (simpleReflection i j * s))⁻¹ := by
    rw [map_mul, hb₂, hb₁, map_mul, mul_inv_rev]
  have hcomp := kpCoveredLocalIntertwiningComposition hn hq hcW hkW volume ι
    (simpleReflection i j) s hlen b₁ b₂ hb₁ hb₂ f g (hInt _ _ hb g)
  have hquarter := kpRealQuarterTurnIntertwining hn hq hcW hkW hij.symm ι
    (k (Real.pi / 2)) b₁ (hkq _) hb₁ G g
  calc
    I (simpleReflection i j * s) (b₂ * b₁) f g = _ := hcomp.trans hquarter
    _ = _ := ?_
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  change G (ι (k (Real.pi / 2)) * ι (L (u t)) * g') =
    cotangentMellinWeight z t * G (ι (k (cotangentAngle t) * d) * g)
  simpa only [g', map_mul, mul_assoc] using hpoint t

set_option maxHeartbeats 800000 in
/-- In a length-additive real Weyl step, the cotangent operator applied to joint jets of the
shorter integral yields the composite integral multiplied by the reciprocal gamma factor of
the pulled-back simple root. -/
def KPRealCoveredIntertwiningJetStepStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots n K).Nonempty → IsCoveringMap p → ∀ (hA : ∀ a : A, a ^ n = 1),
  let W := (Pᵥ).coveredFactor p
  let q := (Pᵥ).coveredFactorProjection p
  let ι := W.subtype
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let L := (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)
    q ((Pᵥ).coveredFactorProjection_surjective p hsurj) ((Pᵥ).coveredFactorProjection_ker_le_center p hc)
    ((Pᵥ).coveredFactorProjection_ker_pow p hk)).default.val
  let I := kpCoveredLocalIntertwiningIntegral volume L ι
  ∀ (s : Equiv.Perm (Fin (m + 1))) {i j : Fin (m + 1)}, ∀ (_hij : j.val = i.val + 1),
    permutationInversionCount (m + 1) (simpleReflection i j * s) =
      permutationInversionCount (m + 1) (simpleReflection i j) + permutationInversionCount (m + 1) s →
    ∀ (b₁ b₂ : W), q b₁ = (permutation (m + 1) ℝ (simpleReflection i j))⁻¹ →
    q b₂ = (permutation (m + 1) ℝ s)⁻¹ →
    ∀ (ω : M →* ℂˣ), IsKPRootPowerHeckeCharacter D c ω (s.symm i) (s.symm j) χ →
    ∀ (Kθ : Compacts ℝ) (Kx : Compacts X) (qx : ℕ),
    ∃ (k : ℝ → W) (B : ℂ → Jet (Kθ ×ˢ Kx) (2 + qx) →L[ℂ] Jet Kx qx),
      Continuous k ∧ (∀ t, q (k t) = blockRotation (m + 1) i t) ∧
      DifferentiableOn ℂ B {z | -1 < z.re} ∧
      ∀ (ν : V) (f : E → ℂ),
        IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
          (kpEisensteinTwist D c ν ω) f →
        (∀ u g, f (ι (L u) * g) = f g) →
        (∀ (a : Equiv.Perm (Fin (m + 1))) (b : W), q b = (permutation (m + 1) ℝ a)⁻¹ →
          ∀ g, Integrable (kpCoveredLocalIntertwiningIntegrand L ι a b f g)
            (Measure.pi fun _ : InversionRoot a => volume)) →
        let z := (dᵥ).exponent / (n : ℂ) + (ν (s.symm i) - ν (s.symm j))
        0 < z.re →
        ∀ (g : X → E) (η : X → ℂ) (J : Jet (Kθ ×ˢ Kx) (2 + qx)),
          (∀ θ ∈ Icc 0 Real.pi, ∀ x,
            compactTestJetEval (Kθ ×ˢ Kx) (2 + qx) (θ, x) J =
              η x * I s b₂ f (ι (k θ * ((k (Real.pi / 2))⁻¹ * b₁)) * g x)) →
          ∀ x, compactTestJetEval Kx qx x (B z J) =
            gammaReal.denominator ((n : ℂ) * z + ((dᵥ).parity.val : ℂ)) *
              (η x * I (simpleReflection i j * s) (b₂ * b₁) f (g x))

set_option maxHeartbeats 2300000 in
theorem kpRealCoveredIntertwiningJetStep :
    KPRealCoveredIntertwiningJetStepStatement (X := X) D c hv χ U := by
  intro hζ hp hA W q ι hsurj hc hk L I s i j hij hlen b₁ b₂ hb₁ hb₂ ω hχ Kθ Kx qx
  obtain ⟨k, hkcont, hk₀, hkq, _, hstep⟩ :=
    kpRealCoveredCotangentStep D c hv χ U hζ hp hA s hij hlen b₁ b₂ hb₁ hb₂ ω hχ
  obtain ⟨C, hC⟩ := hasCompactTestJetCurry (F := ℂ) Kθ Kx 2 qx
  obtain ⟨T, hTD, hTV⟩ := kpRealCotangentJetNormalization n (dᵥ).parity Kθ Kx 2 qx (by decide)
  refine ⟨k, fun z => (T z).comp C, hkcont, hkq, ?_, ?_⟩
  · exact hTD.clm_comp (differentiableOn_const C)
  intro ν f hf hU hInt z hz g η J hJ y
  obtain ⟨hcomposite, hOdd, _⟩ := hstep ν f hf hU hInt
  let d := (k (Real.pi / 2))⁻¹ * b₁
  let G := I s b₂ f
  have hJ' (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) (y : X) :
      nestedCompactTestJetEval (F := ℂ) Kθ Kx 2 qx (θ, y) (C J) =
        η y * G (ι (k θ) * (ι d * g y)) := by
    rw [hC, hJ θ hθ y]
    simp only [G, d, map_mul, mul_assoc]
  have hends (ho : (dᵥ).parity ≠ 0) (y : X) :
      nestedCompactTestJetEval (F := ℂ) Kθ Kx 2 qx (0, y) (C J) +
        nestedCompactTestJetEval (F := ℂ) Kθ Kx 2 qx (Real.pi, y) (C J) = 0 := by
    rw [hJ' 0 ⟨le_rfl, Real.pi_pos.le⟩ y, hJ' Real.pi ⟨Real.pi_pos.le, le_rfl⟩ y,
      hk₀, map_one, one_mul, ← mul_add, hOdd ho, mul_zero]
  change compactTestJetEval Kx qx y (T z (C J)) = _
  have hcomp : I (simpleReflection i j * s) (b₂ * b₁) f (g y) =
      ∫ t : ℝ, cotangentMellinWeight z t * G (ι (k (cotangentAngle t) * d) * g y) :=
    hcomposite (g y)
  rw [hTV (C J) hends z hz, hcomp]
  apply congrArg (gammaReal.denominator ((n : ℂ) * z + ((dᵥ).parity.val : ℂ)) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  let θ := cotangentAngle t
  have hθ := cotangentAngle_mem_Ioo t
  change cotangentMellinWeight z t *
      nestedCompactTestJetEval (F := ℂ) Kθ Kx 2 qx (θ, y) (C J) =
    η y * (cotangentMellinWeight z t * G (ι (k θ * d) * g y))
  rw [hJ' θ ⟨hθ.1.le, hθ.2.le⟩ y]
  simp only [map_mul, mul_assoc]
  exact mul_left_comm _ _ _

end Langlands.KazhdanPatterson
