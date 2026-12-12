import Langlands.Covering.KazhdanPatterson.KPRealSelectedQuarterTurn
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCotangentMellin

/-! # The real quarter turn on the open simple-root half-space -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open NumberField Set MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear.PositiveSpherical
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.RealBlockRotation Langlands.Global.HeckeFunctionalEquation
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open scoped Classical

namespace Langlands.KazhdanPatterson

universe u w

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A]

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {i j : Fin (m + 1)} {v : NumberField.InfinitePlace K} (hv : v.IsReal) (χ : HeckeCharacter K)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "V" => (Fin (m + 1) → ℂ)

local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v)
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

local notation "r" => (m + 1)
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "W" => (P).coveredFactor p
local notation "ι" => (W).subtype
local notation "q" => (Sum.inl ⟨v, hv⟩ : ArchimedeanPlaceIndex K)
local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))

omit [IsTopologicalGroup D.cocycle.Extension] in
/-- The block lift in an adelic real chart agrees with the canonical simple root lift. -/
theorem kpRealSimpleRootLift_eq_of_block
    (hA : ∀ a : A, a ^ n = 1) (hij : j.val = i.val + 1) {x : ℝ → E}
    (hxproj : ∀ t, p (x t) = (P).inclusion r
      (Matrix.GeneralLinearGroup.transvection i j (by omega) t))
    (hx : ∀ t, ∃ (b e : ℕ) (h : b + e = r) (y : AdelicBlockUnipotent K b e),
      x t = U.lift h y) (t : ℝ) :
    x t = kpRealPlaceSimpleRootLift D hv hA hij.symm t := by
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  have hn := Nat.pos_of_neZero n
  let L := borelUnipotentSplitting hc hk hn hsurj
  have hL : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U hn hc hk hsurj
  obtain ⟨b, e, h, y, heq⟩ := hx t
  change x t = L.val ((P).upperUnipotentInclusion (kpRealSimpleRoot hij.symm t))
  rw [heq, ← hL h y]
  congr 1
  apply Subtype.ext
  change blockUnipotent h (Multiplicative.toAdd y) =
    (P).inclusion r (kpRealSimpleRoot hij.symm t).val
  rw [← U.isUnipotentLift h]
  change p (U.lift h y) = _
  rw [← heq, hxproj]
  exact congrArg ((P).inclusion r) (Units.ext rfl)

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
/-- The place splitting in the selected coordinates gives the adelic root lift. -/
theorem kpRealSimpleRootLift_eq_selected
    (hA : ∀ a : A, a ^ n = 1) (hij : i.val + 1 = j.val) (t : ℝ) :
    kpRealPlaceSimpleRootLift D hv hA hij t =
      ι (kpArchimedeanUpperSplitting D hA q (kpRealSimpleRoot hij t)) := by
  have h := kpArchimedeanPlaceUpperLift P p n (Nat.pos_of_neZero n)
    (kpNumberFieldAdelicProjection_surjective D) (kpNumberFieldAdelicProjection_ker_le_center D)
    (kpNumberFieldAdelicProjection_ker_pow D hA)
  exact (DFunLike.congr_fun h (kpRealSimpleRoot hij t)).symm

/-- The positive quarter turn of a smooth flat family satisfies the selected
continuation conditions at every adelic evaluation point. -/
def KPRealQuarterTurnContinuationStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots n K).Nonempty → IsCoveringMap p → ∀ (_hA : ∀ a : A, a ^ n = 1),
  ∀ (_hij : j.val = i.val + 1), IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ (k x a : ℝ → E), Continuous k →
    (∀ t, p (k t) = (P).inclusion r (blockRotation r i t)) →
    Continuous x → (∀ t, p (x t) = (P).inclusion r
      (Matrix.GeneralLinearGroup.transvection i j (by omega) t)) →
    (∀ t, ∃ (b e : ℕ) (h : b + e = r) (y : AdelicBlockUnipotent K b e), x t = U.lift h y) →
    a 0 = 1 → (∀ s t, a (s + t) = a s * a t) →
    (∀ t, p (a t) = (P).inclusion r (realAnglePositiveCoroot i j t)) →
    (∀ θ ∈ Ioo 0 Real.pi, k (Real.pi / 2) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)) →
    ∀ (f : E → ℂ), Continuous f → IsArchimedeanSmooth p f →
      (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω) (flatBorelFamily p f ν)) →
      ∃ H : V → E → ℂ, IsKPSelectedLocalContinuation volume gap (dᵥ).exponent.re
        (dᵥ).lFactor.denominator H id
        (fun ν g t => flatBorelFamily p f ν (k (Real.pi / 2) * x t * g))

set_option maxHeartbeats 850000 in
theorem kpRealQuarterTurnContinuation :
    KPRealQuarterTurnContinuationStatement D c hv χ U ω (i := i) (j := j) := by
  intro hζ hp hA hij hχ k x a hk hkproj hx hxproj hxU ha₀ haadd haproj hchart f hfc hf hind
  let d := dᵥ
  let u (ν : V) := d.exponent / (n : ℂ) + (ν i - ν j)
  let ε : Fin r → ℝˣ := fun l => if l = j then -1 else 1
  have hw : p (k (Real.pi / 2)) = (P).inclusion r
      (permutation r ℝ (Equiv.swap i j) * Iwasawa.diagonalUnits ε) := by
    rw [hkproj, blockRotation_quarterTurn hij]
  have hnorm := kpRealPlaceSimpleNormalization D c hv χ U ω hζ hp hA hij hχ f hf hind ε
    (k (Real.pi / 2))
  choose H hH hval using fun g => hnorm g hw
  have harg (ν : V) : (n : ℝ) * (u ν).re = d.exponent.re + (gap ν).re := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have he : (n : ℂ) * u ν = d.exponent + gap ν := by
      dsimp only [u]
      rw [mul_add, mul_div_cancel₀ _ hn]
    simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.add_re] using congrArg Complex.re he
  refine ⟨fun ν g => H g ν, fun g => (hH g).mono ?_, ?_⟩
  · intro ν hν
    change -1 < (n : ℝ) * (u ν).re
    rw [harg]
    exact hν
  intro ν hν g
  have hu : 0 < (u ν).re := pos_of_mul_pos_right ((harg ν).symm ▸ hν) (Nat.cast_nonneg _)
  let F := flatBorelFamily p f ν
  have hF : Continuous F := continuous_flatBorelFamily_apply hp.continuous hfc ν
  have hU (t : ℝ) (y : E) : F (x t * y) = F y := by
    obtain ⟨b, e, h, z, hz⟩ := hxU t
    rw [hz]
    exact (hind ν).2 h z y
  have hpos := (kpRealAngleCovariance hv χ D c U hζ hA hij hχ).1 a ha₀ haadd haproj ν F (hind ν)
  have hcot : HasCotangentAmplitude (fun t => F (k (Real.pi / 2) * x t * g))
      (fun t => F (k t * g)) (u ν) := by
    intro θ hθ
    have hs := sin_pos_of_mem_Ioo hθ
    dsimp only
    rw [hchart θ hθ, mul_assoc (x _), hU, mul_assoc (a _), hpos, smul_eq_mul,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'), Complex.ofReal_log hs.le,
      mul_comm (Complex.log (Real.sin θ : ℂ))]
  refine ⟨(hF.comp ((continuous_const.mul hx).mul continuous_const)).measurable,
    hcot.integrable (hF.comp (hk.mul continuous_const)) hu, ?_⟩
  have he := hval g ν hu
  simp only [← kpRealSimpleRootLift_eq_of_block D hv U hA hij hxproj hxU] at he
  rw [add_comm (gap ν) 1]
  exact he

end Langlands.KazhdanPatterson
