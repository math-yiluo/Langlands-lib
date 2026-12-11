import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialLocalCovariance
import Langlands.Covering.KazhdanPatterson.KPRealCoveredIntertwiningJetStep

/-! # Real rank-one normalization of partial archimedean inversion integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open NumberField Set _root_.MeasureTheory TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
open Langlands.Archimedean.RealSwapLandingRankOne (cotan)
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GeneralLinear.PositiveSpherical Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean (continuous_transvectionUnits)
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsReal) (χ : HeckeCharacter K)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
local notation "I" => ArchimedeanPlaceIndex K
local notation "vᵣ" => (Sum.inl ⟨v₀, hv⟩ : I)
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p
local notation "Lᵣ" => (V vᵣ)
local notation "πᵣ" => (P vᵣ).coveredFactorProjection p
local notation "ιᵣ" => (Lᵣ).subtype
local notation "M" => kpPowerCenterPreimage D c
local notation "dᵣ" => realCompletionCharacterData hv (χ.infiniteComponent v₀)
local notation "Jet" => compactTestJetSpace (F := ℂ)
local notation "Pure" g:max => AdelicGL.finite K r (p g) = 1

set_option quotPrecheck true

/-- The real cotangent normalization on joint jets applies to the partial integral
in a length-additive step at one real place. -/
def KPRealPartialIntertwiningJetStepStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  (primitiveRoots n K).Nonempty → IsCoveringMap p → ∀ (hA : ∀ a : A, a ^ n = 1),
  let L := kpArchimedeanUpperSplitting D hA vᵣ
  let int := kpPartialArchimedeanInversionIntegral D hA
  let arg := kpPartialArchimedeanInversionArgument D hA
  ∀ (S : Finset I) (_hS : vᵣ ∈ S) (w w' : I → W) (b b' : ∀ q : I, V q)
    (w₂ : W) {i j : Fin r}, j.val = i.val + 1 →
    permutationInversionCount r (simpleReflection i j * w₂) =
      permutationInversionCount r (simpleReflection i j) + permutationInversionCount r w₂ →
    ∀ (b₁ b₂ : Lᵣ), πᵣ b₁ = (permutation r ℝ (simpleReflection i j))⁻¹ →
    πᵣ b₂ = (permutation r ℝ w₂)⁻¹ →
    w vᵣ = simpleReflection i j * w₂ → b vᵣ = b₂ * b₁ →
    w' vᵣ = w₂ → b' vᵣ = b₂ →
    (∀ q ∈ S.erase vᵣ, w' q = w q) → (∀ q ∈ S.erase vᵣ, b' q = b q) →
    ∀ (ω : M →* ℂˣ), IsKPRootPowerHeckeCharacter D c ω (w₂.symm i) (w₂.symm j) χ →
    ∀ (Kθ : Compacts ℝ) (Kx : Compacts X) (qx : ℕ),
    ∃ (k : ℝ → Lᵣ) (B : ℂ → Jet (Kθ ×ˢ Kx) (2 + qx) →L[ℂ] Jet Kx qx),
      Continuous k ∧ (∀ t, πᵣ (k t) = blockRotation r i t) ∧
      DifferentiableOn ℂ B {z | -1 < z.re} ∧
      ∀ (ν : Fin r → ℂ) (f : E → ℂ),
        IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
          (kpEisensteinTwist D c ν ω) f →
        (∀ u g, f (ιᵣ (L u) * g) = f g) →
        (∀ (a : W) (b₀ : Lᵣ), πᵣ b₀ = (permutation r ℝ a)⁻¹ →
          ∀ g, Integrable (kpCoveredLocalIntertwiningIntegrand L ιᵣ a b₀ f g)
            (Measure.pi fun _ : InversionRoot a => volume)) →
        (∀ g : E, (Pure g) → Integrable (fun x => f (arg S w b x * g))
          (kpPartialArchimedeanInversionMeasure S w)) →
        (∀ g : E, (Pure g) → Integrable (fun x => f (arg S w' b' x * g))
          (kpPartialArchimedeanInversionMeasure S w')) →
        let z := (dᵣ).exponent / (n : ℂ) + (ν (w₂.symm i) - ν (w₂.symm j))
        0 < z.re →
        ∀ (g : X → E) (η : X → ℂ) (J : Jet (Kθ ×ˢ Kx) (2 + qx)), (∀ x, Pure (g x)) →
          (∀ θ ∈ Icc 0 Real.pi, ∀ x,
            compactTestJetEval (Kθ ×ˢ Kx) (2 + qx) (θ, x) J =
              η x * int S w' b' f (ιᵣ (k θ * ((k (Real.pi / 2))⁻¹ * b₁)) * g x)) →
          ∀ x, compactTestJetEval Kx qx x (B z J) =
            gammaReal.denominator ((n : ℂ) * z + ((dᵣ).parity.val : ℂ)) * (η x * int S w b f (g x))

theorem kpRealPartialIntertwiningJetStep : KPRealPartialIntertwiningJetStepStatement (X := X) D c hv χ U := by
  intro hζ hp hA L int arg S hS w w' b b' w₂ i j hij hlen b₁ b₂ hb₁ hb₂ hwq hbq hwq' hbq' hw hb
    ω hχ Kθ Kx qx
  let q : S := ⟨vᵣ, hS⟩
  let Pᵣ := (P vᵣ)
  let hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let hq := Pᵣ.coveredFactorProjection_surjective p hsurj
  let hcW := Pᵣ.coveredFactorProjection_ker_le_center p hc
  let hkW := Pᵣ.coveredFactorProjection_ker_pow p hk
  let u := kpRealSimpleRoot hij.symm
  let x (t : ℝ) : Lᵣ := L (u t)
  have hι (a : Lᵣ) : p (ιᵣ a) = Pᵣ.inclusion r (πᵣ a) :=
    (Pᵣ.inclusion_coveredFactorProjection p a).symm
  have huc : Continuous u := by
    apply Continuous.subtype_mk
    exact continuous_transvectionUnits (ne_of_succ hij.symm)
  have hxc : Continuous x :=
    ((continuous_kpArchimedeanUpperSplitting D hA hp.isLocalHomeomorph vᵣ).comp huc).subtype_mk _
  have hx₀ : x 0 = 1 := by
    have hu₀ : u 0 = 1 := by
      apply Subtype.ext
      apply Units.ext
      simp [u, kpRealSimpleRoot, PositiveSpherical.transvectionUnit, Matrix.transvection]
    change L (u 0) = 1
    rw [hu₀, map_one]
  have hxq (t : ℝ) : πᵣ (x t) = Matrix.GeneralLinearGroup.transvection i j (ne_of_succ hij.symm) t :=
    projection_kpArchimedeanUpperSplitting D hA vᵣ (u t)
  obtain ⟨k, a, hkcont, hk₀, hkq, _, _, ha₀, haq, haadd, hchart⟩ :=
    kpRealRankOneAngleLift r hij Lᵣ πᵣ (Pᵣ.isCoveringMap_component_comap hp) x hxc hx₀ hxq
  obtain ⟨C, hC⟩ := hasCompactTestJetCurry (F := ℂ) Kθ Kx 2 qx
  obtain ⟨T, hTD, hTV⟩ := kpRealCotangentJetNormalization n (dᵣ).parity Kθ Kx 2 qx (by decide)
  refine ⟨k, fun z => (T z).comp C, hkcont, hkq, hTD.clm_comp (differentiableOn_const C), ?_⟩
  intro ν f hf hU hInt hLong hShort z hz g η J hg hJ y
  obtain ⟨hUpper, hPos, hOdd⟩ :=
    kpRealCoveredCorootCovariance D c hv χ U hn hq hcW hkW ιᵣ hζ hA hι
      ω ν f hf hU hInt w₂ b₂ hb₂ i j hij hχ
  let d := (k (Real.pi / 2))⁻¹ * b₁
  let G := int S w' b' f
  let g' := ιᵣ d * g y
  let localI := kpCoveredLocalIntertwiningIntegral volume L ιᵣ w₂ b₂ f
  have hfin {e : E} (c₀ : Lᵣ) (he : Pure e) : Pure (ιᵣ c₀ * e) := by
    rw [map_mul, map_mul, hι, ArchimedeanPlaceModel.finite_inclusion, he, one_mul]
  have hLiftCov (c₀ : Lᵣ) (z₀ : ℂ)
      (hc₀ : ∀ e, localI (ιᵣ c₀ * e) = z₀ * localI e) {e : E} (he : Pure e) :
      G (ιᵣ c₀ * e) = z₀ * G e := by
    have hcov := (kpPartialArchimedeanLocalCovariance D hA S q w' b' f e (hShort e he)).2
      c₀ z₀ (hShort (ιᵣ c₀ * e) (hfin c₀ he))
    refine hcov fun e' => ?_
    change kpCoveredLocalIntertwiningIntegral volume L ιᵣ (w' vᵣ) (b' vᵣ) f (ιᵣ c₀ * e') =
      z₀ * kpCoveredLocalIntertwiningIntegral volume L ιᵣ (w' vᵣ) (b' vᵣ) f e'
    rw [hwq', hbq']
    exact hc₀ e'
  have hupper (t : ℝ) {e : E} (he : Pure e) : G (ιᵣ (x t) * e) = G e := by
    have hLocal (e₀ : E) : localI (ιᵣ (x t) * e₀) = localI e₀ := hUpper (u t) e₀
    simpa only [one_mul] using hLiftCov (x t) 1 (fun e₀ => (hLocal e₀).trans (one_mul _).symm) he
  have hpositive (t : ℝ) {e : E} (he : Pure e) :
      G (ιᵣ (a t) * e) = Complex.exp ((z + 1) * (t : ℂ)) * G e :=
    hLiftCov (a t) _ (hPos a ha₀ haadd haq t) he
  have hodd (ho : (dᵣ).parity ≠ 0) {e : E} (he : Pure e) :
      G e + G (ιᵣ (k Real.pi) * e) = 0 := by
    rw [hLiftCov (k Real.pi) (-1) (fun e' => by
      rw [neg_one_mul]
      exact eq_neg_of_add_eq_zero_right (hOdd (k Real.pi) (hkq Real.pi) ho e')) he, neg_one_mul, add_neg_cancel]
  have hJ' (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) (x₀ : X) :
      nestedCompactTestJetEval (F := ℂ) Kθ Kx 2 qx (θ, x₀) (C J) =
        η x₀ * G (ιᵣ (k θ) * (ιᵣ d * g x₀)) := by
    rw [hC, hJ θ hθ x₀]
    simp only [G, d, map_mul, mul_assoc]
  have hends (ho : (dᵣ).parity ≠ 0) (x₀ : X) :
      nestedCompactTestJetEval (F := ℂ) Kθ Kx 2 qx (0, x₀) (C J) +
        nestedCompactTestJetEval (F := ℂ) Kθ Kx 2 qx (Real.pi, x₀) (C J) = 0 := by
    rw [hJ' 0 ⟨le_rfl, Real.pi_pos.le⟩ x₀, hJ' Real.pi ⟨Real.pi_pos.le, le_rfl⟩ x₀,
      hk₀, map_one, one_mul, ← mul_add, hodd ho (hfin d (hg x₀)), mul_zero]
  have hg' : Pure g' := hfin d (hg y)
  have hpoint (t : ℝ) :
      G (ιᵣ (k (Real.pi / 2)) * ιᵣ (L (u t)) * g') =
        cotangentMellinWeight z t * G (ιᵣ (k (cotangentAngle t)) * g') := by
    let θ := cotangentAngle t
    have hθ : θ ∈ Ioo 0 Real.pi := cotangentAngle_mem_Ioo t
    have hfac := congrArg ιᵣ (hchart θ hθ)
    rw [cotan_cotangentAngle] at hfac
    simp only [map_mul] at hfac
    change G (ιᵣ (k (Real.pi / 2)) * ιᵣ (x t) * g') = _
    simp only [hfac, mul_assoc]
    rw [hupper _ (hfin _ (hfin _ hg')), hpositive _ (hfin _ hg')]
    apply congrArg (· * G (ιᵣ (k θ) * g'))
    have hsin := Real.sin_pos_of_mem_Ioo hθ
    change Complex.exp ((z + 1) * (Real.log (Real.sin θ) : ℂ)) = (Real.sin θ : ℂ) ^ (z + 1)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hsin.ne'), ← Complex.ofReal_log hsin.le, mul_comm]
  have hcomp := (kpPartialArchimedeanReducedWord D hA S q w w' b b'
    (simpleReflection i j) w₂ hlen b₁ b₂ hb₁ hwq hbq hwq' hbq' hw hb f (g y) (hLong _ (hg y))).2
  have hquarter := kpRealQuarterTurnIntertwining hn hq hcW hkW hij.symm ιᵣ
    (k (Real.pi / 2)) b₁ (hkq _) hb₁ G (g y)
  have hcomposite : int S w b f (g y) =
      ∫ t : ℝ, G (ιᵣ (k (Real.pi / 2)) * ιᵣ (L (u t)) * g') := hcomp.trans hquarter
  change compactTestJetEval Kx qx y (T z (C J)) = _
  rw [hTV (C J) hends z hz, hcomposite]
  apply congrArg (gammaReal.denominator ((n : ℂ) * z + ((dᵣ).parity.val : ℂ)) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  let θ := cotangentAngle t
  have hθ := cotangentAngle_mem_Ioo t
  change cotangentMellinWeight z t * nestedCompactTestJetEval (F := ℂ) Kθ Kx 2 qx (θ, y) (C J) =
    η y * G (ιᵣ (k (Real.pi / 2)) * ιᵣ (L (u t)) * g')
  rw [hJ' θ ⟨hθ.1.le, hθ.2.le⟩ y, hpoint t]
  exact mul_left_comm _ _ _

end Langlands.KazhdanPatterson
