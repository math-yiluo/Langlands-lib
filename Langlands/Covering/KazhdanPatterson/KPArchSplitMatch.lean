import Langlands.Covering.KazhdanPatterson.KPArchSplitWeyl
import Langlands.Covering.KazhdanPatterson.KPArchRealStar
import Langlands.Covering.KazhdanPatterson.KPArchComplexStar
import Langlands.Covering.KazhdanPatterson.KPTracePlaceMatch

/-! # Local matching for regular split powers at infinity -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical Matrix.Norms.Operator Real
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration KTheory NumberField
open WeilHilbertSymbol _root_.MeasureTheory _root_.MeasureTheory.Measure
open NormalizedTwoCocycle.Extension (projection sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K}
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "L" => GeneralLinear 2 F
local notation "B" => baseChange K F 2
local notation "X" => GeneralLinear 2 K
variable {𝕜 : Type} [RCLike 𝕜]
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜

private theorem infiniteWeyl_image (φ : v.Completion ≃+* 𝕜) (hφ : Isometry φ)
    (hd : v.mult = Module.finrank ℝ 𝕜) (x : X) :
    kpTracePlaceWeyl x w =
      √(‖weylDiscriminant (Matrix.GeneralLinearGroup.map φ.toRingHom (B x))‖ ^ Module.finrank ℝ 𝕜) := by
  have hn (u : K) : ‖φ (algebraMap K v.Completion u)‖ = v u := by
    rw [hφ.norm_map_of_map_zero (map_zero φ), InfinitePlace.Completion.algebraMap_apply,
      ← (WithAbs.equiv v.1).apply_symm_apply u]
    exact InfinitePlace.Completion.norm_coe (v := v) _
  change √(v (weylDiscriminant x) ^ v.mult) = _
  rw [hd, ← map_weylDiscriminant, ← hn]
  change _ = √(‖φ (weylDiscriminant (Matrix.GeneralLinearGroup.map (algebraMap K v.Completion) x))‖ ^ Module.finrank ℝ 𝕜)
  rw [← map_weylDiscriminant]

section General
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c)
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension

private theorem coverIntegral_image (e : L ≃ₜ* G) (x : X) (δ : E) (u : E → ℂ) (f : G → ℂ)
    (hu : ∀ h : E, u (h * δ * h⁻¹) =
      f (e (projection S h) * e (B x) ^ n * (e (projection S h))⁻¹))
    (ν : Measure (LeftQuotient (glCentralizer (B x)))) :
    coverOrbitalIntegral S (B x) δ ν u = orbitalIntegral (B x) ν (fun y => f (e y ^ n)) := by
  apply integral_congr_ae
  filter_upwards with q
  let y := Quotient.out q
  have h := hu (sectionMap S y)⁻¹
  rw [inv_inv, map_inv, NormalizedTwoCocycle.Extension.projection_sectionMap, map_inv, inv_inv] at h
  refine h.trans ?_
  conv => rhs; rw [← Quotient.out_eq q]
  change f ((e y)⁻¹ * e (B x) ^ n * e y) = f (e (y⁻¹ * B x * y) ^ n)
  rw [map_mul, map_mul, map_inv]
  exact congrArg f (by simpa only [inv_inv] using
    (conj_pow (a := (e y)⁻¹) (b := e (B x)) (i := n)).symm)

private theorem split_place_match [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (η : Measure 𝕜) [η.IsAddHaarMeasure] (e : L ≃ₜ* G) (x : X) (δ : E)
    (hw : ∀ y : X, kpTracePlaceWeyl y w = √(‖weylDiscriminant (e (B y))‖ ^ Module.finrank ℝ 𝕜))
    (p : G) (a b : 𝕜ˣ) (hx : p⁻¹ * e (B x) * p = triangle a b 0) (hab : a ^ n ≠ b ^ n)
    (u : E → ℂ) (f t : G → ℂ) (hf : Continuous f) (ht : Continuous t)
    (hs : SliceInvariant f) (hr : SliceInvariant t)
    (hu : ∀ h : E, u (h * δ * h⁻¹) =
      t (e (projection S h) * e (B x) ^ n * (e (projection S h))⁻¹))
    (hi : (∫ z, t (triangle (a ^ n) (b ^ n) z) ∂η) = ∫ z, f (triangle a b z) ∂η) :
    kpTracePlaceMatch C.datum w x δ (fun y => f (e y)) u := by
  intro ν hν hνr
  have h : a ≠ b := fun h => hab (congrArg (· ^ n) h)
  obtain ⟨d,hd⟩ := split_power_orbital e (B x) p hx h ν hνr η
  have h₁ := hd 1 (by simpa using h) f hf hs
  simp only [pow_one] at h₁
  have h₂ := hd n hab t ht hr
  rw [hi] at h₂
  rw [coverIntegral_image C e x δ u t hu ν, hw, hw, map_pow, map_pow,
    ← Complex.real_smul, ← Complex.real_smul, h₁, h₂]

end General

/-- Real coordinates on the linear group of a real completion. -/
def realLinearIso (hv : v.IsReal) : L ≃ₜ* GeneralLinear 2 ℝ where
  toHomeomorph := realPlaceLinearHomeomorph hv 2
  map_mul' := map_mul (Matrix.GeneralLinearGroup.map (realPlaceRingEquiv hv).toRingHom)

/-- Complex coordinates on the linear group of a complex completion. -/
def complexLinearIso (hv : v.IsComplex) : L ≃ₜ* GeneralLinear 2 ℂ where
  toHomeomorph := complexLinearHomeomorph hv
  map_mul' := map_mul (kpComplexPlaceLinearEquiv hv 2)

open InfinitePlace.Completion

theorem realLinearIso_weyl (hv : v.IsReal) (x : X) :
    kpTracePlaceWeyl x w = √(‖weylDiscriminant (realLinearIso hv (B x))‖ ^ Module.finrank ℝ ℝ) :=
  infiniteWeyl_image (ringEquivRealOfIsReal hv) (isometry_extensionEmbeddingOfIsReal hv)
    (by rw [hv.mult_eq_one, Module.finrank_self]) x

theorem complexLinearIso_weyl (hv : v.IsComplex) (x : X) :
    kpTracePlaceWeyl x w = √(‖weylDiscriminant (complexLinearIso hv (B x))‖ ^ Module.finrank ℝ ℂ) :=
  infiniteWeyl_image (ringEquivComplexOfIsComplex hv) (isometry_extensionEmbedding v)
    (by rw [hv.mult_eq_two, Complex.finrank_real_complex]) x

section Real
variable {hζ : (primitiveRoots 2 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ 2 c)
  (hv : v.IsReal)
local notation "πR" => realProjection C hv

/-- The half-angle transfer matches the signed star coordinate at split regular squares. -/
theorem real_split_match (x : X) (ht : x.val.trace ≠ 0) (p : GeneralLinear 2 ℝ) (a b : ℝˣ)
    (hx : p⁻¹ * realImage hv x * p = triangle a b 0) (hab : a ^ 2 ≠ b ^ 2)
    (χ : (πR).ker →* ℂ) (f : GeneralLinear 2 ℝ → ℂ) (hf : Continuous f)
    (hs : ∀ (k l : Matrix.unitaryGroup (Fin 2) ℝ) g,
      f (Unitary.toUnits k * g * Unitary.toUnits l) = f g) :
    letI := C.topology w
    ∀ σ : PolarSection πR, kpTracePlaceMatch C.datum w x
      (kpTraceStarCoordinate C x w (kpRankTwoTraceSigns (by decide : Even 2) x ht w))
      (fun y => f (realLinearIso hv y)) (σ.transfer χ f) := by
  let := C.topology w
  intro σ
  exact split_place_match C volume (realLinearIso hv) x _ (realLinearIso_weyl hv) p a b hx hab
    _ f (halfTransfer f) hf (continuous_halfTransfer hf) (sliceInvariant_of_bi hs)
    (sliceInvariant_halfTransfer f) (fun h => real_star_transfer C hv x ht χ f h σ)
    (integral_triangle_halfTransfer volume rfl hs a b)
end Real

section Complex
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c) (hv : v.IsComplex)
local notation "πC" => complexProjection C hv

/-- The radial transfer matches the complex star coordinate at split regular powers. -/
theorem complex_split_match (x : X) (p : GeneralLinear 2 ℂ) (a b : ℂˣ)
    (hx : p⁻¹ * complexLinearIso hv (B x) * p = triangle a b 0) (hab : a ^ n ≠ b ^ n)
    (χ : (πC).ker →* ℂ) (f : GeneralLinear 2 ℂ → ℂ) (hf : Continuous f)
    (hs : ∀ (k l : Matrix.unitaryGroup (Fin 2) ℂ) g,
      f (Unitary.toUnits k * g * Unitary.toUnits l) = f g) :
    kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w 1)
      (fun y => f (complexLinearIso hv y))
      (complexTransfer πC (complexLift C hv) (complexLift_proj C hv) χ n f) := by
  exact split_place_match C volume (complexLinearIso hv) x _ (complexLinearIso_weyl hv) p a b hx hab
    _ f (radialTransfer n f) hf (continuous_radialTransfer (NeZero.pos n) hf) (sliceInvariant_of_bi hs)
    (sliceInvariant_radialTransfer n f) (complex_star_transfer C hv χ f x)
    (integral_triangle_radialTransfer volume Complex.finrank_real_complex (NeZero.pos n) hs a b)
end Complex

end Langlands.KazhdanPatterson.KPArchRadial
