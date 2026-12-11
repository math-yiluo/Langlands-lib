import Langlands.Covering.KazhdanPatterson.KPRealFlatNormalization
import Langlands.Covering.KazhdanPatterson.KPRealOppositeAngleChart
import Langlands.Covering.KazhdanPatterson.KPRealOppositeLocalInverse

/-! # The quadratic real inverse on an adelic rotation slice -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Set Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Archimedean.RealBlockRotation Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical Real ContDiff

attribute [local instance] trivialCoefficientAction

universe u w

section FlatHeight

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E]

/-- The flat family divided by the Iwasawa height character at the base point of
the rotation slice. -/
def kpRealRotationFlatFamily (p : E →* AdelicGL K r) (f : E → ℂ)
    (g : E) (ν : Fin r → ℂ) (y : E) : ℂ :=
  (borelIwasawaHeightCharacter ν (p g))⁻¹ * flatBorelFamily p f ν y

/-- The rescaled flat family has the original rotation amplitude when the
real component of the base point is orthogonal. -/
theorem kpRealRotationFlatFamily_apply_rotation {p : E →* AdelicGL K r}
    (P : ArchimedeanPlaceModel K ℝ) (i : ℕ) {k : ℝ → E}
    (hkproj : ∀ t, p (k t) = (P).inclusion r (blockRotation r i t))
    {g : E} (hg : P.component (p g) ∈ unitaryCompact ℝ r)
    (f : E → ℂ) (ν : Fin r → ℂ) (t : ℝ) :
    kpRealRotationFlatFamily p f g ν (k t * g) = f (k t * g) := by
  have hheight : borelIwasawaHeightCharacter ν (p (k t * g)) =
      borelIwasawaHeightCharacter ν (p g) := by
    rw [map_mul, hkproj]
    simp only [borelIwasawaHeightCharacter, iwasawaNorm_inclusion_mul_of_mem_unitaryCompact
      (blockRotation_mem_unitaryCompact r i t) hg]
  have hnonzero : borelIwasawaHeightCharacter ν (p g) ≠ 0 := Complex.exp_ne_zero _
  rw [kpRealRotationFlatFamily, flatBorelFamily_eq_borelIwasawaHeightCharacter, hheight,
    ← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]

end FlatHeight

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) 2) r) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ) {i j : Fin r}

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "M" => kpPowerCenterPreimage D c
local notation "V" => (Fin r → ℂ)
local notation "R" => KPRealRotationCircle

omit [IsTopologicalGroup D.cocycle.Extension] in
private theorem eq_angle_of_flat
    (hζ : (primitiveRoots 2 K).Nonempty) (hA : ∀ a : A, a ^ 2 = 1)
    (hij : j.val = i.val + 1) {inducing : M →* ℂˣ} {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D c inducing i j χ)
    {k x a : ℝ → E} (hk : ∀ s t, k (s + t) = k s * k t)
    (hkproj : ∀ t, p (k t) = (P).inclusion r (blockRotation r i t))
    (hx : ∀ t, ∃ (b e : ℕ) (h : b + e = r) (y : AdelicBlockUnipotent K b e), x t = U.lift h y)
    (ha₀ : a 0 = 1) (ha : ∀ s t, a (s + t) = a s * a t)
    (haproj : ∀ t, p (a t) = (P).inclusion r (realAnglePositiveCoroot i j t))
    {δ : ℝ} (hchart : ∀ θ ∈ Ioo 0 π, k (π / 2 + δ) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ + δ)))
    {f : E → ℂ} (hind : ∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν inducing) (flatBorelFamily p f ν))
    {g : E} (hg : (P).component (p g) ∈ unitaryCompact ℝ r)
    {z : ℂ → V} (hz : ∀ u, (realCompletionCharacterData hv (χ.infiniteComponent v)).exponent / 2 +
      (z u i - z u j) = u) {N : ℂ → E → ℂ}
    (hN : IsKPRealRotationLocalNormalization k x δ (fun u => kpRealRotationFlatFamily p f g (z u)) N g)
    (hF : ContDiff ℝ 1 (fun t => kpRealRotationFlatFamily p f g (z 0) (k t * g)))
    (hanti : Function.Antiperiodic (fun t => kpRealRotationFlatFamily p f g (z 0) (k t * g)) (2 * π))
    (t : ℝ) :
    EqOn (fun u => N u (k t * g))
      (fun u => kpRealRotationNormalizedAngle δ (kpRealRotationAmplitude hF.continuous hanti) u
        (t : R)) {u : ℂ | -(1 / 2 : ℝ) < u.re} := by
  have hpos := (kpRealAngleCovariance hv χ D c U hζ hA hij hχ).1 a ha₀ ha haproj
  refine hN.eq_angle hk hchart ?_ ?_ ?_ hF hanti t
  · intro u t y
    obtain ⟨b, e, h, z', hroot⟩ := hx t
    rw [kpRealRotationFlatFamily, kpRealRotationFlatFamily, hroot, (hind (z u)).2 h z']
  · intro u t y
    have hcor := hpos (z u) _ (hind (z u)) t y
    rw [Nat.cast_ofNat, hz u] at hcor
    rw [kpRealRotationFlatFamily, kpRealRotationFlatFamily, hcor]
    exact mul_left_comm _ _ _
  · intro u θ
    rw [kpRealRotationFlatFamily_apply_rotation P i.val hkproj hg,
      kpRealRotationFlatFamily_apply_rotation P i.val hkproj hg]

/-- The two local continuations at opposite signed representatives compose to
twice the initial value on the common quadratic real strip at an orthogonal
base point. The first continuation must give the second amplitude on the slice. -/
def KPRealQuadraticFlatSliceInverseStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots 2 K).Nonempty → (∀ a : A, a ^ 2 = 1) → IsCoveringMap p →
  ∀ (hij : j.val = i.val + 1) (k x a : ℝ → E),
    Continuous k → k 0 = 1 → (∀ s t, k (s + t) = k s * k t) →
    (∀ t, p (k t) = (P).inclusion r (blockRotation r i t)) →
    Continuous x → x 0 = 1 →
    (∀ t, p (x t) = (P).inclusion r (Matrix.GeneralLinearGroup.transvection i j (by omega) t)) →
    (∀ t, ∃ (b e : ℕ) (h : b + e = r) (y : AdelicBlockUnipotent K b e), x t = U.lift h y) →
    Continuous a → a 0 = 1 → (∀ s t, a (s + t) = a s * a t) →
    (∀ t, p (a t) = (P).inclusion r (realAnglePositiveCoroot i j t)) →
    (∀ θ ∈ Ioo 0 π, k (π / 2) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)) →
  ∀ (ε : A →* ℂˣ) (b : A), k (2 * π) = inl D.cocycle b → (ε b : ℂ) = -1 →
  ∀ {inducing inducing' : M →* ℂˣ} {χ χ' : HeckeCharacter K},
    IsKPRootPowerHeckeCharacter D c inducing i j χ → IsKPRootPowerHeckeCharacter D c inducing' i j χ' →
  ∀ (f f' : E → ℂ), IsArchimedeanSmooth p f → IsArchimedeanSmooth p f' →
    IsGenuine (inl D.cocycle) ε f → IsGenuine (inl D.cocycle) ε f' →
    (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν inducing) (flatBorelFamily p f ν)) →
    (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν inducing') (flatBorelFamily p f' ν)) →
  ∀ (g : E), (P).component (p g) ∈ unitaryCompact ℝ r →
  ∀ (z z' : ℂ → V),
    (∀ u, (realCompletionCharacterData hv (χ.infiniteComponent v)).exponent / 2 +
      (z u i - z u j) = u) →
    (∀ u, (realCompletionCharacterData hv (χ'.infiniteComponent v)).exponent / 2 +
      (z' u i - z' u j) = u) →
  ∀ (N N' : ℂ → E → ℂ),
    IsKPRealRotationLocalNormalization k x 0 (fun u => kpRealRotationFlatFamily p f g (z u)) N g →
    IsKPRealRotationLocalNormalization k x (-π) (fun u => kpRealRotationFlatFamily p f' g (z' u)) N' g →
  ∀ u : ℂ, -(1 / 2 : ℝ) < u.re → u.re < 1 / 2 →
    (∀ t : ℝ, N u (k t * g) = f' (k t * g)) → N' (-u) g = 2 * f g

set_option maxHeartbeats 650000 in
theorem kpRealQuadraticFlatSliceInverse : KPRealQuadraticFlatSliceInverseStatement D c hv U
    (i := i) (j := j) := by
  intro hζ hA hp hij k x a hkcont hk₀ hk hkproj hxcont hx₀ hxproj hx
    hacont ha₀ ha haproj hchart ε b hturn hsign inducing inducing' χ χ' hχ hχ' f f'
    hf hf' hgen hgen' hind hind' g hg z z' hz hz' N N' hN hN' u hl hr hmid
  have hchartPositive : ∀ θ ∈ Ioo 0 π, k (π / 2 + 0) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ + 0)) := by
    simpa only [add_zero] using hchart
  have hchartNegative : ∀ θ ∈ Ioo 0 π, k (π / 2 + (-π)) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ + (-π))) := by
    rw [show π / 2 + (-π) = -(π / 2) by ring]
    simpa only [sub_eq_add_neg] using
      kpRealOppositeAngleChart P i j hp hij k x a hk₀ hk (hkproj π)
        hxcont hx₀ hxproj hacont ha₀ haproj hchart
  have hrot := kpRealRotationFlatFamily_apply_rotation P i.val hkproj hg
  have hF : ContDiff ℝ 1 (fun t => kpRealRotationFlatFamily p f g (z 0) (k t * g)) := by
    simpa only [hrot] using (contDiff_coveredRealRotationAmplitude P i.val hkcont hk₀ hk hkproj hf g).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hG : ContDiff ℝ 1 (fun t => kpRealRotationFlatFamily p f' g (z' 0) (k t * g)) := by
    simpa only [hrot] using (contDiff_coveredRealRotationAmplitude P i.val hkcont hk₀ hk hkproj hf' g).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hantiF : Function.Antiperiodic (fun t => kpRealRotationFlatFamily p f g (z 0) (k t * g)) (2 * π) := by
    simpa only [hrot] using isGenuine_coveredRealRotation_antiperiodic hk hturn hsign hgen g
  have hantiG : Function.Antiperiodic (fun t => kpRealRotationFlatFamily p f' g (z' 0) (k t * g)) (2 * π) := by
    simpa only [hrot] using isGenuine_coveredRealRotation_antiperiodic hk hturn hsign hgen' g
  have hleft := eq_angle_of_flat D c hv U hζ hA hij hχ hk hkproj hx ha₀ ha haproj
    hchartPositive hind hg hz hN hF hantiF
  have hright := eq_angle_of_flat D c hv U hζ hA hij hχ' hk hkproj hx ha₀ ha haproj
    hchartNegative hind' hg hz' hN' hG hantiG
  have hneg : -(1 / 2 : ℝ) < (-u).re := by
    rw [Complex.neg_re]
    linarith
  have houter := hright 0 hneg
  simp only [hk₀, one_mul, AddCircle.coe_zero] at houter
  have hopposite := kpRealRotationLocalNormalization_opposite hk₀ hF hG hantiF hantiG hl hr
    (fun t => by simpa only [hrot, hmid t] using (hleft t hl).symm)
    (by simpa only [sub_zero] using houter.symm)
  have hbase := hrot f (z 0) 0
  rw [hk₀, one_mul] at hbase
  exact hopposite.trans (congrArg (2 * ·) hbase)

end Langlands.KazhdanPatterson
