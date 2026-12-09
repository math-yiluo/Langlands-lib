import Langlands.Covering.BrylinskiDeligne.KubotaIntegralSplitting
import Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelProof
import Langlands.Covering.KazhdanPatterson.SteinbergPushout

/-! # Splitting the rank-one Steinberg pushout over the integral points of `SL(2)` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne KTheory
open NormalizedTwoCocycle.Extension (inl projection mul_left)
open GroupExtensionPushout (Section)
open scoped MatrixGroups

attribute [local instance] trivialCoefficientAction

universe u w

variable {F A : Type u} [Field F] [CommGroup A]

/-- Two homomorphisms on the kernel of the Steinberg projection of `SL₂` agreeing on the torus
defects `h(a) h(b) h(ab)⁻¹` at the simple root are equal: by the rank-one theorem of Matsumoto
(`typeARankOneMatsumotoKernel`) these defects generate the kernel. -/
theorem rankOneKernelCharacter_ext {θ₁ θ₂ : (typeASteinbergProjection 1 F).ker →* A}
    (h : ∀ a b : Fˣ, θ₁ (typeASteinbergDefect (TypeARoot.simple (m := 1) 0) a b) =
      θ₂ (typeASteinbergDefect (TypeARoot.simple (m := 1) 0) a b)) : θ₁ = θ₂ := by
  obtain ⟨-, e, he⟩ := typeARankOneMatsumotoKernel F
  have hd (a b : Fˣ) : e (SymplecticSteinbergK2.symbol a b) =
      typeASteinbergDefect (TypeARoot.simple (m := 1) 0) a b :=
    Subtype.ext (he _ ⟨0, rfl⟩ a b)
  have hc : θ₁.comp e.toMonoidHom = θ₂.comp e.toMonoidHom :=
    SymplecticSteinbergK2.hom_ext fun a b => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hd, h]
  ext k
  have hk := congrArg (fun f => f (e.symm k)) hc
  simpa using hk

variable (s : SteinbergSymbol F A)

theorem kubotaSteinbergLift_right (y : TypeASteinbergGroup 1 F) :
    (kubotaSteinbergLift s y).right = typeASteinbergProjection 1 F y :=
  congrArg (fun f => f y) (projection_comp_kubotaSteinbergLift s)

/-- The kernel coefficient of the lift of the Steinberg group of `SL₂` to Kubota's cover: the
kernel of the Steinberg projection goes to the coefficients `A`. -/
def kubotaKernelCharacter : (typeASteinbergProjection 1 F).ker →* A where
  toFun k := (kubotaSteinbergLift s k).left
  map_one' := by
    rw [OneMemClass.coe_one, map_one]
    rfl
  map_mul' k₁ k₂ := by
    have htriv (g : SL(2, F)) (d : A) : g • d = d := rfl
    rw [Subgroup.coe_mul, map_mul, mul_left, htriv, kubotaSteinbergLift_right,
      kubotaSteinbergLift_right, k₁.property, k₂.property]
    simp

theorem kubotaKernelCharacter_defect (a b : Fˣ) :
    kubotaKernelCharacter s (typeASteinbergDefect (TypeARoot.simple (m := 1) 0) a b) =
      (s a b)⁻¹ := by
  change (kubotaSteinbergLift s
    (SteinbergGroup.torusDefect (typeASteinbergData 1) (TypeARoot.simple (m := 1) 0) a b)).left = _
  rw [kubotaSteinbergLift_torusDefect]
  rfl

theorem kubotaSteinbergLift_kernel (k : (typeASteinbergProjection 1 F).ker) :
    kubotaSteinbergLift s k = inl (kubotaCocycle s) (kubotaKernelCharacter s k) := by
  apply NormalizedTwoCocycle.Extension.ext
  · rfl
  · rw [kubotaSteinbergLift_right, k.property]
    rfl

/-- The kernel coefficient of the lift to Kubota's cover is the homomorphism `ρ` whenever `ρ`
sends the torus defect at the simple root to `s(a, b)⁻¹`. -/
theorem kubotaKernelCharacter_eq (ρ : (typeASteinbergProjection 1 F).ker →* A)
    (hρ : ∀ a b : Fˣ, ρ (typeASteinbergDefect (TypeARoot.simple (m := 1) 0) a b) = (s a b)⁻¹) :
    kubotaKernelCharacter s = ρ :=
  rankOneKernelCharacter_ext fun a b => by rw [kubotaKernelCharacter_defect, hρ]

/-- The coefficient of the lift to Kubota's cover of the section of the Steinberg projection
used for `steinbergPushoutCocycle`. -/
def kubotaPushoutCorrection (g : SL(2, F)) : A :=
  (kubotaSteinbergLift s
    (Section.ofSurjective (typeASteinbergProjection_surjective 1 F) g)).left

/-- **Comparison of factor sets.** If `ρ` sends the torus defect at the simple root to
`s(a, b)⁻¹`, the factor set of the Steinberg pushout along `ρ` differs from Kubota's factor set
of `s` by the coboundary of `kubotaPushoutCorrection`:
`σ(g, h) c(g h) = c(g) c(h) a(g, h)`, with `σ` the pushout factor set, `c` the correction and `a`
Kubota's factor set. -/
theorem steinbergPushoutCocycle_mul_kubotaPushoutCorrection
    (hc : (typeASteinbergProjection 1 F).ker ≤ Subgroup.center (TypeASteinbergGroup 1 F))
    (ρ : (typeASteinbergProjection 1 F).ker →* A)
    (hρ : ∀ a b : Fˣ, ρ (typeASteinbergDefect (TypeARoot.simple (m := 1) 0) a b) = (s a b)⁻¹)
    (g h : SL(2, F)) :
    steinbergPushoutCocycle hc ρ (g, h) * kubotaPushoutCorrection s (g * h) =
      kubotaPushoutCorrection s g * kubotaPushoutCorrection s h * kubotaFactor s g h := by
  let S := Section.ofSurjective (q := typeASteinbergProjection 1 F)
    (typeASteinbergProjection_surjective 1 F)
  have hk : (S.factorKernel g h : TypeASteinbergGroup 1 F) * S (g * h) = S g * S h := by
    simp [Section.factorKernel]
  have hL := congrArg (fun y => (kubotaSteinbergLift s y).left) hk
  have htriv (k : SL(2, F)) (d : A) : k • d = d := rfl
  simp only [map_mul, mul_left, htriv, kubotaSteinbergLift_kernel s (S.factorKernel g h),
    kubotaSteinbergLift_right, S.map_apply, NormalizedTwoCocycle.Extension.inl_left,
    NormalizedTwoCocycle.Extension.inl_right, NormalizedTwoCocycle.one_left, mul_one] at hL
  simp only [kubotaCocycle_apply] at hL
  rw [kubotaKernelCharacter_eq s ρ hρ] at hL
  change ρ (S.factorKernel g h) * kubotaPushoutCorrection s (g * h) = _
  exact hL

variable {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀] (val : Valuation F Γ₀)

/-- **Splitting of the rank-one Steinberg pushout over `SL(2, 𝒪)`.** If `ρ` sends the torus
defect at the simple root to `s(a, b)⁻¹` for a symbol `s` trivial on pairs of units and on
principal units in the first argument, the pushout extension `steinbergPushoutCocycle hc ρ`
splits over the integral points of `SL(2)` for the valuation ring `𝒪 = {y | val y ≤ 1}`. -/
def rankOnePushoutIntegralSplitting
    (hc : (typeASteinbergProjection 1 F).ker ≤ Subgroup.center (TypeASteinbergGroup 1 F))
    (ρ : (typeASteinbergProjection 1 F).ker →* A)
    (hρ : ∀ a b : Fˣ, ρ (typeASteinbergDefect (TypeARoot.simple (m := 1) 0) a b) = (s a b)⁻¹)
    {O : Subring F} (hO : ∀ y, y ∈ O ↔ val y ≤ 1)
    (hU : ∀ a b : Fˣ, val (a : F) = 1 → val (b : F) = 1 → s a b = 1)
    (hP : ∀ a b : Fˣ, val ((a : F) - 1) < 1 → s a b = 1) :
    integralSpecialLinear 2 O →* (steinbergPushoutCocycle hc ρ).Extension where
  toFun g := ⟨kubotaIntegralCorrection val s g.val * (kubotaPushoutCorrection s g.val)⁻¹, g.val⟩
  map_one' := by
    apply NormalizedTwoCocycle.Extension.ext
    · have h1 : kubotaIntegralCorrection val s (1 : SL(2, F)) = 1 :=
        kubotaIntegralCorrection_of_eq_zero val s (by simp)
      have h2 : kubotaPushoutCorrection s (1 : SL(2, F)) = 1 := by
        rw [kubotaPushoutCorrection, Section.map_one, map_one]
        rfl
      change kubotaIntegralCorrection val s (1 : SL(2, F)) *
        (kubotaPushoutCorrection s (1 : SL(2, F)))⁻¹ = 1
      rw [h1, h2, inv_one, mul_one]
    · rfl
  map_mul' g h := by
    have htriv (k : SL(2, F)) (d : A) : k • d = d := rfl
    apply NormalizedTwoCocycle.Extension.ext
    · simp only [mul_left, htriv]
      change kubotaIntegralCorrection val s (g.val * h.val) *
          (kubotaPushoutCorrection s (g.val * h.val))⁻¹ =
        kubotaIntegralCorrection val s g.val * (kubotaPushoutCorrection s g.val)⁻¹ *
          (kubotaIntegralCorrection val s h.val * (kubotaPushoutCorrection s h.val)⁻¹) *
          steinbergPushoutCocycle hc ρ (g.val, h.val)
      have hrel := steinbergPushoutCocycle_mul_kubotaPushoutCorrection s hc ρ hρ g.val h.val
      rw [eq_mul_inv_of_mul_eq hrel,
        kubotaIntegralCorrection_mul hU hP (integral_of_mem_integralSpecialLinear hO g.2)
          (integral_of_mem_integralSpecialLinear hO h.2)]
      set κg := kubotaIntegralCorrection val s g.val
      set κh := kubotaIntegralCorrection val s h.val
      set lg := kubotaPushoutCorrection s g.val
      set lh := kubotaPushoutCorrection s h.val
      set lgh := kubotaPushoutCorrection s (g.val * h.val)
      set z := kubotaFactor s g.val h.val
      calc κg * κh * z * lgh⁻¹ = κg * κh * z * lgh⁻¹ * (lg⁻¹ * lg) * (lh⁻¹ * lh) := by
            rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
        _ = κg * lg⁻¹ * (κh * lh⁻¹) * (lg * lh * z * lgh⁻¹) := by ac_rfl
    · rfl

@[simp] theorem rankOnePushoutIntegralSplitting_right
    (hc : (typeASteinbergProjection 1 F).ker ≤ Subgroup.center (TypeASteinbergGroup 1 F))
    (ρ : (typeASteinbergProjection 1 F).ker →* A)
    (hρ : ∀ a b : Fˣ, ρ (typeASteinbergDefect (TypeARoot.simple (m := 1) 0) a b) = (s a b)⁻¹)
    {O : Subring F} (hO : ∀ y, y ∈ O ↔ val y ≤ 1)
    (hU : ∀ a b : Fˣ, val (a : F) = 1 → val (b : F) = 1 → s a b = 1)
    (hP : ∀ a b : Fˣ, val ((a : F) - 1) < 1 → s a b = 1) (g : integralSpecialLinear 2 O) :
    (rankOnePushoutIntegralSplitting s val hc ρ hρ hO hU hP g).right = g.val :=
  rfl

end Langlands.KazhdanPatterson
