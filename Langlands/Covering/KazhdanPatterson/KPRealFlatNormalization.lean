import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPRealAngleCovariance
import Langlands.Covering.KazhdanPatterson.KPRealSimpleNormalization

/-! # The real local simple-reflection integral in the adelic flat family -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField Set _root_.MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.HeckeFunctionalEquation Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealSwapLandingRankOne
open scoped Classical NNReal Matrix.Norms.Operator

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- Left multiplication by a one-place orthogonal matrix preserves the
Iwasawa norm when the component at that place is orthogonal. -/
theorem iwasawaNorm_inclusion_mul_of_mem_unitaryCompact {P : ArchimedeanPlaceModel K ℝ}
    {x : GeneralLinear r ℝ} {y : AdelicGL K r}
    (hx : x ∈ unitaryCompact ℝ r) (hy : P.component y ∈ unitaryCompact ℝ r) (i : Fin r) :
    iwasawaNorm K r i (P.inclusion r x * y) = iwasawaNorm K r i y := by
  let t := P.component y
  let z := t⁻¹ * x * t
  have hz : z ∈ unitaryCompact ℝ r := mul_mem (mul_mem (inv_mem hy) hx) hy
  have hy' : P.inclusion r t * P.offPlace y = y := P.inclusion_mul_offPlace y
  have hcomm : Commute (P.inclusion r z) (P.offPlace y) :=
    P.commute_inclusion (P.component_offPlace y) z
  have htz : t * z = x * t := by simp [z, ← mul_assoc]
  have heq : P.inclusion r x * y = y * P.inclusion r z := by
    calc
      P.inclusion r x * y = P.inclusion r (x * t) * P.offPlace y := by
        rw [map_mul, mul_assoc, hy']
      _ = P.inclusion r (t * z) * P.offPlace y := by rw [htz]
      _ = _ := by rw [map_mul, mul_assoc, hcomm.eq, ← mul_assoc, hy']
  rw [heq]
  exact iwasawaNorm_mul_right K r i y ⟨_, P.inclusion_mem_standardCompact hz⟩

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal) (χ : HeckeCharacter K)
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (i j : Fin r) (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "dᵥ" => realCompletionCharacterData hv (χ.infiniteComponent v)
local notation "V" => (Fin r → ℂ)

/-- In the lifted real angle chart, the simple-reflection integral of an adelic flat family
has a holomorphic local normalization on the adjacent strip at every point with orthogonal
component at the given place. -/
def KPRealFlatNormalizationStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots n K).Nonempty → (∀ a : A, a ^ n = 1) →
  j.val = i.val + 1 → IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ (k x a : ℝ → E), Continuous k → k 0 = 1 →
    (∀ s t, k (s + t) = k s * k t) →
    (∀ t, p (k t) = (Pᵥ).inclusion r (blockRotation r i t)) →
    a 0 = 1 → (∀ s t, a (s + t) = a s * a t) →
    (∀ t, p (a t) = (Pᵥ).inclusion r (realAnglePositiveCoroot i j t)) →
    (∀ θ ∈ Ioo 0 Real.pi, k (Real.pi / 2) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)) →
    (∀ t, ∃ (b e : ℕ) (h : b + e = r) (y : AdelicBlockUnipotent K b e), x t = U.lift h y) →
    ∀ (f : E → ℂ), IsArchimedeanSmooth p f →
      (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ω) (flatBorelFamily p f ν)) →
      ∀ g : E, (Pᵥ).component (p g) ∈ unitaryCompact ℝ r →
        let u : V → ℂ := fun ν => (dᵥ).exponent / (n : ℂ) + (ν i - ν j)
        ∃ N : V → ℂ,
          DifferentiableOn ℂ N {ν | -1 < (n : ℝ) * (u ν).re} ∧
          ∀ ν : V, 0 < (u ν).re →
            (dᵥ).lFactor.denominator (1 + n * (ν i - ν j)) * N ν =
              (dᵥ).lFactor.denominator (n * (ν i - ν j)) *
                ∫ y : ℝ, flatBorelFamily p f ν (k (Real.pi / 2) * x y * g)

theorem kpRealFlatNormalization : KPRealFlatNormalizationStatement D c hv χ U i j ω := by
  intro hζ hA hij hχ k x a hk hk₀ hkadd hkproj ha₀ haadd haproj hchart hx f hf hind g hg
  let P := (Pᵥ)
  let d := (dᵥ)
  let m := d.exponent / (n : ℂ)
  let u : V → ℂ := fun ν => m + (ν i - ν j)
  let line : ℂ → V := fun s => Pi.single i (s - m)
  let B : V → ℂ := fun ν => borelIwasawaHeightCharacter ν (p g)
  let F : ℂ → E → ℂ := fun s y => (B (line s))⁻¹ * flatBorelFamily p f (line s) y
  have hne : j ≠ i := by omega
  have hline (s : ℂ) : u (line s) = s := by
    simp only [u, line, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero, add_sub_cancel]
  have hB (ν : V) : B ν ≠ 0 := Complex.exp_ne_zero _
  have hBdiff : Differentiable ℂ B := by
    obtain ⟨b, hb⟩ := exists_isBorelIwasawaDiagonal (p g)
    simpa only [B, borelIwasawaHeightCharacter_eq_borelHeightCharacter _ hb] using
      differentiable_borelHeightCharacter b
  have hu : Differentiable ℂ u :=
    ((differentiable_apply i).sub (differentiable_apply j)).const_add m
  have hrot (ν : V) (θ : ℝ) : flatBorelFamily p f ν (k θ * g) = B ν * f (k θ * g) := by
    rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul, hkproj]
    simp only [B, borelIwasawaHeightCharacter,
      iwasawaNorm_inclusion_mul_of_mem_unitaryCompact (blockRotation_mem_unitaryCompact r i θ) hg]
  have hFrot (s : ℂ) (θ : ℝ) : F s (k θ * g) = f (k θ * g) := by
    simp only [F, hrot, ← mul_assoc, inv_mul_cancel₀ (hB _), one_mul]
  have hF₀ : IsArchimedeanSmooth p (F 0) :=
    (hf.flatBorelFamily (line 0)).smul _
  have hU (ν : V) (t : ℝ) (y : E) :
      flatBorelFamily p f ν (x t * y) = flatBorelFamily p f ν y := by
    obtain ⟨b, e, h, z, hz⟩ := hx t
    rw [hz, (hind ν).2 h z]
  obtain ⟨hpos, hodd⟩ := kpRealAngleCovariance hv χ D c U hζ hA hij hχ
  have hA' (ν : V) (t : ℝ) (y : E) :
      flatBorelFamily p f ν (a t * y) =
        Complex.exp ((u ν + 1) * (t : ℂ)) * flatBorelFamily p f ν y :=
    hpos a ha₀ haadd haproj ν _ (hind ν) t y
  obtain ⟨N, hN, hNval⟩ := kpRealSimpleNormalization («p» := p) P i n (NeZero.pos n)
    d.parity k x a F g hk hk₀ hkadd hkproj hF₀ hchart
    (fun s t y => by simp only [F, hU])
    (fun s t y => by simp only [F, hA', hline]; ring)
    (fun s θ => (hFrot s θ).trans (hFrot 0 θ).symm)
    (fun ho => by
      have h := hodd k (hkproj Real.pi) (line 0) _ (hind (line 0)) ho g
      change F 0 g + F 0 (k Real.pi * g) = 0
      simp only [F, ← mul_add, h, mul_zero])
  have hintegrand (ν : V) (y : ℝ) :
      flatBorelFamily p f ν (k (Real.pi / 2) * x y * g) =
        B ν * F (u ν) (k (Real.pi / 2) * x y * g) := by
    have hy : y ∈ cotan '' Ioo 0 Real.pi := by rw [cotan_image]; exact mem_univ y
    obtain ⟨θ, hθ, rfl⟩ := hy
    have hval (ν' : V) :
        flatBorelFamily p f ν' (k (Real.pi / 2) * x (cotan θ) * g) =
          Complex.exp ((u ν' + 1) * (Real.log (Real.sin θ) : ℂ)) *
            (B ν' * f (k θ * g)) := by
      rw [hchart θ hθ, mul_assoc (x _), hU, mul_assoc (a _), hA', hrot]
    simp only [F, hval, hline]
    rw [mul_left_comm _ (B (line (u ν))),
      ← mul_assoc (B (line (u ν)))⁻¹ (B (line (u ν))), inv_mul_cancel₀ (hB _), one_mul]
    ring
  refine ⟨fun ν => B ν * N (u ν),
    hBdiff.differentiableOn.mul (hN.comp hu.differentiableOn (fun _ h => h)), ?_⟩
  intro ν hν
  have harg : (n : ℂ) * u ν = (n : ℂ) * (ν i - ν j) + d.exponent := by
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    change (n : ℂ) * (m + (ν i - ν j)) = _
    rw [mul_add, mul_comm (n : ℂ) m, show m * (n : ℂ) = d.exponent from div_mul_cancel₀ _ hn,
      add_comm]
  simp only [RealCharacterData.lFactor, realTateL, ReciprocalEntire.denominator_shift]
  rw [show (n : ℂ) * (ν i - ν j) + (d.exponent + d.parity.val) =
      (n : ℂ) * u ν + d.parity.val by rw [harg]; ring,
    show 1 + (n : ℂ) * (ν i - ν j) + (d.exponent + d.parity.val) =
      1 + (n : ℂ) * u ν + d.parity.val by rw [harg]; ring]
  simp only [hintegrand, integral_const_mul]
  rw [mul_left_comm _ (B ν), hNval (u ν) hν]
  ring

end Langlands.KazhdanPatterson
