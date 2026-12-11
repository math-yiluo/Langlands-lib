import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialLocalCovariance
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningJetComposition
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceRightJetNormalization

/-! # Complex rank-one normalization of partial archimedean inversion integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Langlands.KazhdanPatterson

open NumberField Set _root_.MeasureTheory TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.ComplexSwapJacquet (chart)
open scoped Classical Manifold Matrix.Norms.Operator RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsComplex)

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "G" => GeneralLinear r ℂ
local notation "W" => Equiv.Perm (Fin r)
local notation "I" => ArchimedeanPlaceIndex K
local notation "vC" => (Sum.inr ⟨v₀, hv⟩ : I)
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p
local notation "V₀" => (V vC)
local notation "Q₀" => (P vC).coveredFactorProjection p
local notation "ι₀" => (V₀).subtype
local notation "Jet" => compactTestJetSpace (F := ℂ)
local notation "Pure" g:max => AdelicGL.finite K r (p g) = 1

set_option quotPrecheck true

/-- The complex split lift, with its single-place support in the codomain. -/
def kpComplexPlaceCoveredLift (s : G →* E) (hs : ∀ x, p (s x) = (P vC).inclusion r x) : G →* V₀ :=
  s.codRestrict _ (fun x => ⟨x, (hs x).symm⟩)

theorem projection_kpComplexPlaceCoveredLift (s : G →* E)
    (hs : ∀ x, p (s x) = (P vC).inclusion r x) (x : G) :
    Q₀ (kpComplexPlaceCoveredLift D hv s hs x) = x := by
  change (P vC).component (p (s x)) = x
  rw [hs, ArchimedeanPlaceModel.component_inclusion]

private theorem complexUpperSplitting_eq (s : G →* E)
    (hs : ∀ x, p (s x) = (P vC).inclusion r x) (hA : ∀ a : A, a ^ n = 1) :
    (ι₀).comp (kpArchimedeanUpperSplitting D hA vC) = s.comp (upperUnipotent r ℂ).subtype := by
  apply hom_eq_of_pow_surjective (kpNumberFieldAdelicProjection_ker_le_center D)
    (kpNumberFieldAdelicProjection_ker_pow D hA)
    (upperUnipotentPowerEquiv n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)).surjective
  intro u
  change p ((kpArchimedeanUpperSplitting D hA vC u : V₀) : E) = p (s u.val)
  rw [← (P vC).inclusion_coveredFactorProjection p,
    projection_kpArchimedeanUpperSplitting, hs]

/-- For an inverse Weyl lift at a split complex place the central difference from the
split inverse Weyl element can be moved to the fixed right argument. -/
theorem kpComplexCoveredLocalIntegral_eq (s : G →* E)
    (hs : ∀ x, p (s x) = (P vC).inclusion r x) (hA : ∀ a : A, a ^ n = 1) (w : W) (b : V₀)
    (hb : Q₀ b = (permutation r ℂ w)⁻¹) (f : E → ℂ) (g : E) (x : G) :
    let d := (b : E) * (s ((permutation r ℂ w)⁻¹))⁻¹
    kpCoveredLocalIntertwiningIntegral (kpArchimedeanScalarMeasure vC)
      (kpArchimedeanUpperSplitting D hA vC) ι₀ w b f (s x * g) =
      kpComplexIntertwiningIntegral w (fun z => f (s z * (d * g))) x := by
  intro d
  let L := kpArchimedeanUpperSplitting D hA vC
  let wInv := (permutation r ℂ w)⁻¹
  have hd : d ∈ Subgroup.center E := by
    apply kpNumberFieldAdelicProjection_ker_le_center D
    change p ((b : E) * (s wInv)⁻¹) = 1
    rw [map_mul, map_inv, ← (P vC).inclusion_coveredFactorProjection p b, hb, hs, mul_inv_cancel]
  have hb' : (b : E) = d * s wInv := (inv_mul_cancel_right _ _).symm
  have hL (u : upperUnipotent r ℂ) : ι₀ (L u) = s u.val :=
    DFunLike.congr_fun (complexUpperSplitting_eq D hv s hs hA) u
  simp only [kpCoveredLocalIntertwiningIntegral, kpComplexIntertwiningIntegral, kpComplexCoordinateMeasure]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  let a := (inversionCoordinates (F := ℂ) w).symm y
  let u : upperUnipotent r ℂ := ⟨a.val, inversionUnipotent_le_upperUnipotent w a.property⟩
  change f (ι₀ (b * L u) * (s x * g)) = f (s (wInv * u.val * x) * (d * g))
  rw [map_mul, hL, show ι₀ b = d * s wInv from hb']
  simp only [map_mul]
  congr 1
  calc
    _ = (d * (s wInv * (s u.val * s x))) * g := by simp only [mul_assoc]
    _ = _ := by
      rw [← Subgroup.mem_center_iff.mp hd (s wInv * (s u.val * s x))]
      simp only [mul_assoc]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The complex polar normalization on joint jets applies to the partial integral in
a length-additive step at one complex place. -/
def KPComplexPartialIntertwiningJetStepStatement (s : G →* E)
    (hs : ∀ x, p (s x) = (P vC).inclusion r x) (hA : ∀ a : A, a ^ n = 1) : Prop :=
  let int := kpPartialArchimedeanInversionIntegral D hA
  let arg := kpPartialArchimedeanInversionArgument D hA
  ∀ (S : Finset I) (_hS : vC ∈ S) (w w' : I → W) (b b' : ∀ q : I, V q)
    (w₂ : W) {i j : Fin r} (hij : j.val = i.val + 1),
    let τ := Equiv.swap i j
    let b₁ := kpComplexPlaceCoveredLift D hv s hs ((permutation r ℂ τ)⁻¹)
    permutationInversionCount r (τ * w₂) = permutationInversionCount r τ + permutationInversionCount r w₂ →
    ∀ (b₂ : V₀), Q₀ b₂ = (permutation r ℂ w₂)⁻¹ →
    w vC = τ * w₂ → b vC = b₂ * b₁ → w' vC = w₂ → b' vC = b₂ →
    (∀ q ∈ S.erase vC, w' q = w q) → (∀ q ∈ S.erase vC, b' q = b q) →
    ∀ (k : Fin r → ℤ) (Ka : Compacts (ℝ × ℝ)) (Kx : Compacts X) (qx : ℕ),
    let k' := k ∘ w₂.symm
    ∃ B : ℂ → Jet (Ka ×ˢ Kx) (3 + qx) →L[ℂ] Jet Kx qx,
      DifferentiableOn ℂ B {z | -1 < z.re} ∧
      ∀ (z : Fin r → ℂ) (f : E → ℂ), z ∈ kpComplexIntertwiningRegion w₂ →
        0 < (z (w₂.symm i) - z (w₂.symm j)).re →
        (∀ g : E, (Pure g) → Integrable (fun x => f (arg S w b x * g))
          (kpPartialArchimedeanInversionMeasure S w)) →
        (∀ g : E, (Pure g) → Integrable (fun x => f (arg S w' b' x * g))
          (kpPartialArchimedeanInversionMeasure S w')) →
        (∀ g : E, (fun x => int (S.erase vC) w' b' f (s x * g)) ∈
          principalSeries ℂ r (kpComplexCharacterFamily k z)) →
        ∀ (g : X → E) (η : X → ℂ) (J : Jet (Ka ×ˢ Kx) (3 + qx)), (∀ x, Pure (g x)) →
          (∀ a ∈ Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi, ∀ x,
            compactTestJetEval (Ka ×ˢ Kx) (3 + qx) (a, x) J =
              kpComplexIntertwiningAnglePhase k' i j a *
                (η x * int S w' b' f (s (kpComplexIntertwiningAngleBlock hij a) * g x))) →
          ∀ x, let δ := z (w₂.symm i) - z (w₂.symm j)
            compactTestJetEval Kx qx x (B δ J) =
              gammaComplex.denominator (complexSimpleGammaArgument n (k' j - k' i) δ) * (η x * int S w b f (g x))

theorem kpComplexPartialIntertwiningJetStep (s : G →* E)
    (hs : ∀ x, p (s x) = (P vC).inclusion r x) (hA : ∀ a : A, a ^ n = 1) :
    KPComplexPartialIntertwiningJetStepStatement (X := X) D hv s hs hA := by
  intro S hS w w' b b' w₂ i j hij τ b₁ hlen b₂ hb₂ hwq hbq hwq' hbq' hw hb k Ka Kx qx k'
  let int := kpPartialArchimedeanInversionIntegral D hA
  let q : S := ⟨vC, hS⟩
  let L := kpArchimedeanUpperSplitting D hA vC
  let μ := kpArchimedeanScalarMeasure vC
  have hb₁ : Q₀ b₁ = (permutation r ℂ τ)⁻¹ := projection_kpComplexPlaceCoveredLift D hv s hs _
  obtain ⟨C, hC⟩ := hasCompactTestJetCurry (F := ℂ) Ka Kx 3 qx
  obtain ⟨T, hTD, hTV⟩ := kpComplexRightJetNormalization (X := X) n r k' hij Ka Kx 3 qx (by decide)
  refine ⟨fun z => (2 : ℂ) • (T z).comp C, ?_, ?_⟩
  · change DifferentiableOn ℂ ((2 : ℂ) • (fun z => (T z).comp C)) {z | -1 < z.re}
    exact (hTD.clm_comp (differentiableOn_const C)).const_smul (2 : ℂ)
  intro z f hz hzδ hLong hShort hF g η J hg hJ y δ
  let d := (b₂ : E) * (s ((permutation r ℂ w₂)⁻¹))⁻¹
  let F₀ := int (S.erase vC) w' b' f
  let F (x : X) (a : G) := F₀ (s a * (d * g x))
  let H (x : X) := η x • kpComplexIntertwiningIntegral w₂ (F x)
  have hH (x : X) : H x ∈ principalSeries ℂ r (kpComplexCharacterFamily k' (z ∘ w₂.symm)) :=
    Submodule.smul_mem _ _ (kpComplexIntertwiningIntegral_mem_principalSeries hz (hF (d * g x)))
  have hFin (a : G) (x : X) : Pure (s a * g x) := by
    rw [map_mul, map_mul, hs, ArchimedeanPlaceModel.finite_inclusion, hg, one_mul]
  have hShortEq (a : G) (x : X) : int S w' b' f (s a * g x) = kpComplexIntertwiningIntegral w₂ (F x) a := by
    have hsplit := (kpPartialArchimedeanLocalCovariance D hA S q w' b' f (s a * g x)
      (hShort _ (hFin a x))).1
    change int S w' b' f (s a * g x) =
      kpCoveredLocalIntertwiningIntegral μ L ι₀ (w' vC) (b' vC) F₀ (s a * g x) at hsplit
    rw [hwq', hbq'] at hsplit
    exact hsplit.trans (kpComplexCoveredLocalIntegral_eq D hv s hs hA w₂ b₂ hb₂ F₀ (g x) a)
  dsimp only [int] at hShortEq
  have hAngle (a : ℝ × ℝ) (ha : a ∈ Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi) (x : X) :
      nestedCompactTestJetEval (F := ℂ) Ka Kx 3 qx (a, x) (C J) =
        kpComplexIntertwiningAnglePhase k' i j a * H x (kpComplexIntertwiningAngleBlock hij a) := by
    rw [hC, hJ a ha x, hShortEq]
    rfl
  have hComp := (kpPartialArchimedeanReducedWord D hA S q w w' b b' τ w₂ hlen b₁ b₂ hb₁ hwq hbq hwq' hbq'
    hw hb f (g y) (hLong _ (hg y))).2
  have hSimple : int S w b f (g y) = 2 * ∫ t : ℂ, int S w' b' f (s (chart i j hij t) * g y) := by
    have hLift := kpComplexCoveredLocalIntegral_eq D hv s hs hA τ b₁ hb₁ (int S w' b' f) (g y) 1
    have hd₁ : (b₁ : E) * (s ((permutation r ℂ τ)⁻¹))⁻¹ = 1 := mul_inv_cancel _
    simp only [map_one, one_mul, hd₁] at hLift
    exact hComp.trans (hLift.trans (by
      simpa only [mul_one] using SimpleLineFamily.intertwiningIntegral_swap_apply hij
        (fun a => int S w' b' f (s a * g y)) (1 : G)))
  dsimp only [int] at hSimple
  have hVal := hTV (z ∘ w₂.symm) H hH (C J) hAngle hzδ y
  change compactTestJetEval Kx qx y (T δ (C J)) =
    gammaComplex.denominator (complexSimpleGammaArgument n (k' j - k' i) δ) * ∫ t : ℂ, H y (chart i j hij t) at hVal
  change compactTestJetEval Kx qx y ((2 : ℂ) • T δ (C J)) = _
  rw [map_smul, smul_eq_mul, hVal, hSimple]
  simp only [H, Pi.smul_apply, smul_eq_mul, ← hShortEq, integral_const_mul]
  ring

end Langlands.KazhdanPatterson
