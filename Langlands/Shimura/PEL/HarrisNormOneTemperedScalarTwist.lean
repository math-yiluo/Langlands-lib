import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension
import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Shimura.Unitary.SimilitudePairChart

/-! # Multiplier twists of Harris representations -/

noncomputable section

open Algebra NumberField MeasureTheory
open Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical Matrix TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The complex power of the absolute real multiplier. -/
def splitMultiplierCharacter (a : ℂ) : σ.Points ℝ →* ℂˣ where
  toFun g := Units.mk0 (Complex.exp (a * (Real.log (multiplier σ g : ℝ) : ℂ)))
    (Complex.exp_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by
    change Complex.exp (a * (Real.log (multiplier σ (g * h) : ℝ) : ℂ)) =
      Complex.exp (a * (Real.log (multiplier σ g : ℝ) : ℂ)) *
        Complex.exp (a * (Real.log (multiplier σ h : ℝ) : ℂ))
    rw [map_mul, Units.val_mul, Real.log_mul (multiplier σ g).ne_zero
      (multiplier σ h).ne_zero, Complex.ofReal_add, mul_add, Complex.exp_add])

private theorem continuous_splitMultiplierCharacter_val (a : ℂ) :
    Continuous fun g => (splitMultiplierCharacter σ a g : ℂ) := by
  have hμ := Units.continuous_val.comp (AlgebraInvolution.Points.continuous_multiplier σ ℝ)
  have hlog : Continuous fun g => Real.log (multiplier σ g : ℝ) :=
    Real.continuousOn_log.comp_continuous hμ fun g => (multiplier σ g).ne_zero
  exact (continuous_const.mul (Complex.continuous_ofReal.comp hlog)).cexp

@[simp] theorem splitMultiplierCharacter_normOne (a : ℂ) (g : normOne σ) :
    splitMultiplierCharacter σ a g.val = 1 := by
  have hg' : multiplier σ g.val ^ 2 = 1 := g.property
  have hg : (multiplier σ g.val : ℝ) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝˣ => (r : ℝ)) hg'
  have hh : Real.log (multiplier σ g.val : ℝ) = 0 := by
    rw [pow_two] at hg
    have hlog := congrArg Real.log hg
    rw [Real.log_mul (multiplier σ g.val).ne_zero (multiplier σ g.val).ne_zero,
      Real.log_one] at hlog
    linarith
  apply Units.ext
  change Complex.exp (a * (Real.log (multiplier σ g.val : ℝ) : ℂ)) = 1
  rw [hh, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- Every continuous central character agrees with a multiplier character on the
positive split centre. -/
theorem exists_splitMultiplierCharacter_on_positiveScalars
    (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) (hχ : Continuous χ) :
    ∃ a : ℂ, ∀ r : positiveRealScalars,
      splitMultiplierCharacter σ a (scalarPoint σ r.val) = χ (scalarCentral σ r.val) := by
  let e (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  let c (t : ℝ) : ℂ := χ (scalarCentral σ (e t))
  have he : Continuous e := by
    rw [Units.continuous_iff]
    exact ⟨Real.continuous_exp, (Real.continuous_exp.inv₀ Real.exp_ne_zero).congr fun t => by
      simp [e]⟩
  have hcentre : Continuous (scalarCentral σ) := (continuous_scalarPoint σ).subtype_mk _
  have hc : Continuous c := Units.continuous_val.comp (hχ.comp (hcentre.comp he))
  have h₀ : c 0 = 1 := by
    change (χ (scalarCentral σ (e 0)) : ℂ) = 1
    rw [show e 0 = 1 from Units.ext Real.exp_zero,
      show scalarCentral σ 1 = 1 from Subtype.ext (map_one (scalarPoint σ)),
      map_one, Units.val_one]
  have hadd (t u : ℝ) : c (t + u) = c t * c u := by
    change (χ (scalarCentral σ (e (t + u))) : ℂ) = _
    rw [show e (t + u) = e t * e u from Units.ext (Real.exp_add t u),
      show scalarCentral σ (e t * e u) = scalarCentral σ (e t) * scalarCentral σ (e u)
        from Subtype.ext (map_mul (scalarPoint σ) (e t) (e u)), map_mul, Units.val_mul]
  obtain ⟨z, hz⟩ := Langlands.ContinuousCharacterReal.exists_eq_exp hc h₀ hadd
  refine ⟨z / 2, fun r => Units.ext ?_⟩
  have hr : e (Real.log (r.val : ℝ)) = r.val := Units.ext (Real.exp_log r.prop)
  have h := hz (Real.log (r.val : ℝ))
  change (χ (scalarCentral σ (e (Real.log (r.val : ℝ)))) : ℂ) =
    Complex.exp (z * (Real.log (r.val : ℝ) : ℂ)) at h
  change Complex.exp ((z / 2) * (Real.log (multiplier σ (scalarPoint σ r.val) : ℝ) : ℂ)) =
    (χ (scalarCentral σ r.val) : ℂ)
  rw [hr] at h
  rw [h, multiplier_scalarPoint, Units.val_pow_eq_pow_val, pow_two,
    Real.log_mul r.val.ne_zero r.val.ne_zero, Complex.ofReal_add]
  congr 1
  ring

variable {E : Type u} {F : Type v}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G" => D.rationalInvolution.Points ℝ
local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "K∞" => D.archimedeanCentralizer C
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "𝔤" => D.complexLieAlgebra
local notation "σ₀" => D.rationalInvolution
local notation "τ" => D.rationalInvolution.baseChange ℝ
local notation "dν" => (τ).lieMultiplier D.injective_algebraMap_real
local notation "s" => splitMultiplierCharacter σ₀

omit [IsScalarTower E F A] in
/-- At the identity the derivative in the algebra coordinate determines the
derivative of the multiplier. -/
theorem hasDerivAt_multiplier_of_realElement {γ : ℝ → G} (h₀ : γ 0 = 1)
    (X : D.realLieAlgebra)
    (hγ : ∀ ℓ : B →ₗ[ℝ] ℝ, HasDerivAt (fun t => ℓ (γ t).realElement) (ℓ X) 0) :
    HasDerivAt (fun t => (multiplier σ₀ (γ t) : ℝ)) (dν X) 0 := by
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℝ B)
    (LinearMap.ker_eq_bot.mpr D.injective_algebraMap_real)
  have hleft (r : ℝ) : ℓ (algebraMap ℝ B r) = r := LinearMap.congr_fun hℓ r
  let c := D.realCoordinates
  let bil := ((LinearMap.mul ℝ B).compr₂ ℓ).compl₁₂ c.symm.toLinearMap
    ((τ).linear.comp c.symm.toLinearMap)
  let T := (LinearMap.toContinuousLinearMap.toLinearMap.comp bil).toContinuousLinearMap
  have hT (x y : B) : T (c x) (c y) = ℓ (x * τ y) := by
    change ℓ (c.symm (c x) * τ (c.symm (c y))) = _
    rw [c.symm_apply_apply, c.symm_apply_apply]
  have hc : HasDerivAt (fun t => c (γ t).realElement) (c (X : B)) 0 := by
    rw [hasDerivAt_pi]
    exact fun i => hγ ((LinearMap.proj i).comp c.toLinearMap)
  have ht := (T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).clm_apply hc
  have hmul (g : G) : T (c g.realElement) (c g.realElement) = (multiplier σ₀ g : ℝ) := by
    have hg := ((τ).mem_similitudes_iff g.val).mp g.prop
    change g.realElement * τ g.realElement = algebraMap ℝ B (multiplier σ₀ g : ℝ) at hg
    rw [hT, hg, hleft]
  have hder : T (c (X : B)) (c (γ 0).realElement) +
      T (c (γ 0).realElement) (c (X : B)) = dν X := by
    have hreal : (γ 0).realElement = 1 := by rw [h₀]; rfl
    rw [hreal, hT, hT, (τ).apply_one, mul_one, one_mul, ← map_add,
      (τ).add_apply_eq_lieMultiplier D.injective_algebraMap_real X, hleft]
  simpa only [Function.comp_apply, hmul, hder] using ht

omit [IsScalarTower E F A] in
private theorem hasDerivAt_splitMultiplierCharacter (a : ℂ)
    {γ : ℝ → G} (h₀ : γ 0 = 1) (X : D.realLieAlgebra)
    (hγ : ∀ ℓ : B →ₗ[ℝ] ℝ, HasDerivAt (fun t => ℓ (γ t).realElement) (ℓ X) 0) :
    HasDerivAt (fun t => (s a (γ t) : ℂ)) (a * (dν X : ℂ)) 0 := by
  have hh : (multiplier σ₀ (γ 0) : ℝ) = 1 := by rw [h₀, map_one, Units.val_one]
  have hd := (hasDerivAt_multiplier_of_realElement D h₀ X hγ).log (multiplier σ₀ (γ 0)).ne_zero
  simpa [splitMultiplierCharacter, hh] using (hd.ofReal_comp.const_mul a).cexp

private def multiplierLieWeight (a : ℂ) : 𝔤 →ₗ[ℂ] ℂ :=
  a • (LinearMap.fst ℂ ℂ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)).comp
    (D.complexLieChartEquiv C).toLinearMap

private theorem multiplierLieWeight_tmul (a : ℂ) (X : D.realLieAlgebra) :
    multiplierLieWeight D C a ((1 : ℂ) ⊗ₜ[ℝ] X) = a * (dν X : ℂ) := by
  change a * (D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] X)).factor = _
  rw [D.complexLieChartEquiv_tmul C, one_smul, HarrisLieAlgebra.factor_mk]

private theorem multiplierLieWeight_lie (a : ℂ) (X Y : 𝔤) :
    multiplierLieWeight D C a ⁅X, Y⁆ = 0 := by
  change a * (D.complexLieChartEquiv C ⁅X, Y⁆).factor = 0
  rw [(D.complexLieChartEquiv C).map_lie, HarrisLieAlgebra.lie_def]
  let c := (D.complexLieChartEquiv C X).factor
  let e := (D.complexLieChartEquiv C Y).factor
  change a * (c * e - e * c) = 0
  rw [mul_comm c e, sub_self, mul_zero]

private theorem multiplierLieWeight_ad (a : ℂ) (k : K∞) (X : 𝔤) :
    multiplierLieWeight D C a ((D.archimedeanPair C).ad k X) =
      multiplierLieWeight D C a X := by
  change a * (D.complexLieChartEquiv C (D.complexAdjoint k.val X)).factor =
    a * (D.complexLieChartEquiv C X).factor
  rw [D.complexLieChartEquiv_complexAdjoint C, harrisAd_factor]

namespace RealRepresentation

variable {D C} (P : RealRepresentation.{u,v,w,h} D C) (a : ℂ)

private def splitTwistAction : G →* (P.Space →L[ℂ] P.Space) where
  toFun g := (s a g : ℂ) • P.action g
  map_one' := by rw [map_one, Units.val_one, map_one, one_smul]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [map_mul, Units.val_mul, smul_apply, mul_apply_eq_comp, map_smul, smul_smul]
    rw [mul_comm (s a g : ℂ)]

private theorem splitTwistAction_apply (g : G) (x : P.Space) :
    splitTwistAction P a g x = (s a g : ℂ) • P.action g x := rfl

private theorem inv_smul_splitTwistAction (g : G) (x : P.Space) :
    (((s a g)⁻¹ : ℂˣ) : ℂ) • splitTwistAction P a g x = P.action g x := by
  rw [splitTwistAction_apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

private abbrev splitTwistCompact : Representation ℂ K∞ P.Space :=
  (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (splitTwistAction P a)).comp K∞.subtype

private theorem splitTwistFinitePart_eq :
    (subrepresentation (splitTwistCompact P a)).toSubmodule = P.finitePart.toSubmodule := by
  let R := P.linearAction.comp K∞.subtype
  ext x
  change FiniteDimensional ℂ (orbitSpan (splitTwistCompact P a) x) ↔
    FiniteDimensional ℂ (orbitSpan R x)
  have he : orbitSpan (splitTwistCompact P a) x = orbitSpan R x := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨k, rfl⟩
      exact (orbitSpan R x).smul_mem (s a k.val : ℂ) (action_mem_orbitSpan R k x)
    · rintro _ ⟨k, rfl⟩
      change P.action k.val x ∈ _
      rw [← inv_smul_splitTwistAction P a k.val x]
      exact (orbitSpan (splitTwistCompact P a) x).smul_mem _
        (action_mem_orbitSpan (splitTwistCompact P a) k x)
  rw [he]

private theorem splitTwistAdmissible :
    Langlands.Archimedean.IsAdmissible (splitTwistAction P a) K∞ := by
  intro m b hb
  let b' : K∞ →* Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun k => (((s a k.val)⁻¹ : ℂˣ) : ℂ) • b k
      map_one' := by simp
      map_mul' := fun k l => by
        simp only [Subgroup.coe_mul, map_mul, mul_inv_rev, Units.val_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  have hi : Continuous fun g => ((s a g : ℂ)⁻¹) :=
    (continuous_splitMultiplierCharacter_val σ₀ a).inv₀ (fun g => (s a g).ne_zero)
  have hb' : Continuous b' := by
    change Continuous fun k : K∞ => (((s a k.val)⁻¹ : ℂˣ) : ℂ) • b k
    simp only [Units.val_inv_eq_inv_val]
    exact (hi.comp continuous_subtype_val).smul hb
  have hle : intertwiners (splitTwistAction P a) K∞ m b ≤ intertwiners P.action K∞ m b' := by
    intro T hT k x
    change T (((((s a k.val)⁻¹ : ℂˣ) : ℂ) • b k) *ᵥ x) = P.action k.val (T x)
    rw [Matrix.smul_mulVec, map_smul]
    have hT_kx : T (b k *ᵥ x) = splitTwistAction P a k.val (T x) := hT k x
    rw [hT_kx, inv_smul_splitTwistAction]
  let : FiniteDimensional ℂ (intertwiners P.action K∞ m b') := P.admissible m b' hb'
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private abbrev splitTwistFinite := (subrepresentation (splitTwistCompact P a)).toSubmodule

private def splitTwistFiniteEquiv : splitTwistFinite P a ≃ₗ[ℂ] P.finitePart.toSubmodule :=
  LinearEquiv.ofEq _ _ (splitTwistFinitePart_eq P a)

private theorem splitTwistFiniteEquiv_val (x : splitTwistFinite P a) :
    (splitTwistFiniteEquiv P a x : P.Space) = x := rfl

private def splitTwistLie : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (splitTwistFinite P a) where
  toLinearMap := ((splitTwistFiniteEquiv P a).symm.conjAlgEquiv ℂ).toLinearMap.comp P.lie.toLinearMap +
    (multiplierLieWeight D C a).smulRight LinearMap.id
  map_lie' {X Y} := by
    let c := (splitTwistFiniteEquiv P a).symm.conjAlgEquiv ℂ
    let d := multiplierLieWeight D C a
    have h₁ (z : ℂ) (L : Module.End ℂ (splitTwistFinite P a)) :
        ⁅L, z • (1 : Module.End ℂ (splitTwistFinite P a))⁆ = 0 := by
      change L * (z • 1) - (z • 1) * L = 0
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
    have h₂ (z : ℂ) (L : Module.End ℂ (splitTwistFinite P a)) :
        ⁅z • (1 : Module.End ℂ (splitTwistFinite P a)), L⁆ = 0 := by
      change (z • 1) * L - L * (z • 1) = 0
      rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
    change c (P.lie ⁅X, Y⁆) + d ⁅X, Y⁆ • 1 = ⁅c (P.lie X) + d X • 1, c (P.lie Y) + d Y • 1⁆
    rw [show d ⁅X, Y⁆ = 0 from multiplierLieWeight_lie D C a X Y, zero_smul, add_zero,
      P.lie.map_lie]
    rw [lie_add, add_lie, add_lie]
    simp only [h₁, h₂, add_zero]
    change c (P.lie X * P.lie Y - P.lie Y * P.lie X) =
      c (P.lie X) * c (P.lie Y) - c (P.lie Y) * c (P.lie X)
    rw [map_sub, map_mul, map_mul]

private theorem splitTwistFiniteEquiv_compactAction (k : K∞) (x : splitTwistFinite P a) :
    splitTwistFiniteEquiv P a (representation (splitTwistCompact P a) k x) =
      (s a k.val : ℂ) • P.compactAction k (splitTwistFiniteEquiv P a x) :=
  Subtype.ext rfl

private theorem splitTwistFiniteEquiv_lie (X : 𝔤) (x : splitTwistFinite P a) :
    splitTwistFiniteEquiv P a (splitTwistLie P a X x) =
      P.lie X (splitTwistFiniteEquiv P a x) +
        multiplierLieWeight D C a X • splitTwistFiniteEquiv P a x := by
  let e := splitTwistFiniteEquiv P a
  change e (e.symm (P.lie X (e x)) + multiplierLieWeight D C a X • x) = _
  rw [map_add, map_smul, e.apply_symm_apply]

private theorem splitTwistFinite_eval (k : K∞) (x : splitTwistFinite P a)
    (ℓ : splitTwistFinite P a →ₗ[ℂ] ℂ) :
    ℓ (representation (splitTwistCompact P a) k x) = (s a k.val : ℂ) *
      (ℓ.comp (splitTwistFiniteEquiv P a).symm.toLinearMap)
        (P.compactAction k (splitTwistFiniteEquiv P a x)) := by
  let e := splitTwistFiniteEquiv P a
  calc
    _ = ℓ (e.symm (e (representation (splitTwistCompact P a) k x))) := by
      rw [e.symm_apply_apply]
    _ = _ := by
      rw [show e (representation (splitTwistCompact P a) k x) =
        (s a k.val : ℂ) • P.compactAction k (e x) from splitTwistFiniteEquiv_compactAction P a k x,
        map_smul, map_smul]
      rfl

private theorem splitTwistGK :
    (D.archimedeanPair C).IsGKModule (representation (splitTwistCompact P a))
      (splitTwistLie P a) := by
  let e := splitTwistFiniteEquiv P a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (isFiniteVector_map_iff (inclusion _) (inclusion_injective _) x).mp x.prop
  · intro x ℓ
    have he := funext (fun k => splitTwistFinite_eval P a k x ℓ)
    rw [he]
    exact ((continuous_splitMultiplierCharacter_val σ₀ a).comp continuous_subtype_val).mul
      (P.isGKModule.2.1 (e x) (ℓ.comp e.symm.toLinearMap))
  · intro γ X h x ℓ
    change D.archimedeanTangent C γ X at h
    obtain ⟨h₀, Y, rfl, hγ⟩ := h
    let L := ℓ.comp e.symm.toLinearMap
    have h₀' : (γ 0).val = (1 : G) := congrArg Subtype.val h₀
    have hd := hasDerivAt_splitMultiplierCharacter D a h₀' Y hγ
    have hp : HasDerivAt (fun t => L (P.compactAction (γ t) (e x)))
        (L (P.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) (e x))) 0 :=
      P.isGKModule.2.2.1 γ _ ⟨h₀, Y, rfl, hγ⟩ (e x) L
    have hs₀ : (s a (γ 0).val : ℂ) = 1 := by rw [h₀', map_one, Units.val_one]
    have hp₀ : P.compactAction (γ 0) (e x) = e x := by rw [h₀, map_one, Module.End.one_apply]
    have hl := hd.mul hp
    simp only [hs₀, hp₀, one_mul] at hl
    rw [show ℓ (splitTwistLie P a ((1 : ℂ) ⊗ₜ[ℝ] Y) x) =
      L (P.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) (e x)) + a * (dν Y : ℂ) * L (e x) by
        change L (e (splitTwistLie P a ((1 : ℂ) ⊗ₜ[ℝ] Y) x)) = _
        rw [show e (splitTwistLie P a ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = _ from
          splitTwistFiniteEquiv_lie P a _ _, map_add, map_smul, multiplierLieWeight_tmul]
        rfl]
    rw [funext fun t => splitTwistFinite_eval P a (γ t) x ℓ,
      add_comm (L (P.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) (e x)))]
    exact hl
  · intro k X x
    apply e.injective
    rw [splitTwistFiniteEquiv_compactAction P a k (splitTwistLie P a X x),
      splitTwistFiniteEquiv_lie P a X x,
      splitTwistFiniteEquiv_lie P a ((D.archimedeanPair C).ad k X)
        (representation (splitTwistCompact P a) k x),
      splitTwistFiniteEquiv_compactAction P a k x,
      map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
      P.isGKModule.2.2.2, multiplierLieWeight_ad, mul_comm (s a k.val : ℂ)]

private theorem splitTwistDifferentiates (X : D.realLieAlgebra) (x : splitTwistFinite P a) :
    HasDerivAt (fun t : ℝ => splitTwistAction P a (D.pointsExp C (t • X)) (x : P.Space))
      (splitTwistLie P a ((1 : ℂ) ⊗ₜ[ℝ] X) x : P.Space) 0 := by
  let e := splitTwistFiniteEquiv P a
  let γ : ℝ → G := fun t => D.pointsExp C (t • X)
  have h₀ : γ 0 = 1 := by
    change D.pointsExp C ((0 : ℝ) • X) = 1
    rw [zero_smul, D.pointsExp_zero]
  have hγ : ∀ ℓ : B →ₗ[ℝ] ℝ, HasDerivAt (fun t => ℓ (γ t).realElement) (ℓ X) 0 :=
    D.hasDerivAt_realExp_smul C X
  have hd := hasDerivAt_splitMultiplierCharacter D a h₀ X hγ
  have hl := hd.smul (P.differentiates X (e x))
  have he : (splitTwistLie P a ((1 : ℂ) ⊗ₜ[ℝ] X) x : P.Space) =
      (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) (e x) : P.Space) + (a * (dν X : ℂ)) • (x : P.Space) := by
    have h := congrArg Subtype.val (splitTwistFiniteEquiv_lie P a ((1 : ℂ) ⊗ₜ[ℝ] X) x)
    rw [multiplierLieWeight_tmul] at h
    exact h
  have hs₀ : (s a (γ 0) : ℂ) = 1 := by rw [h₀, map_one, Units.val_one]
  have hp₀ : P.action (D.pointsExp C ((0 : ℝ) • X)) (e x : P.Space) = (x : P.Space) := by
    rw [show D.pointsExp C ((0 : ℝ) • X) = 1 from h₀, map_one,
      one_apply_eq_self (F := P.Space →L[ℂ] P.Space)]
    exact splitTwistFiniteEquiv_val P a x
  rw [hs₀, hp₀, one_smul] at hl
  rw [he]
  exact hl

/-- Twist an irreducible admissible Harris representation by a complex power of
the absolute multiplier, including its differentiated finite-vector action. -/
def twistSplitMultiplier : RealRepresentation.{u,v,w,h} D C where
  Space := P.Space
  action := splitTwistAction P a
  continuous_action :=
    ((continuous_splitMultiplierCharacter_val σ₀ a).comp continuous_fst).smul P.continuous_action
  irreducible := by
    refine ⟨P.irreducible.1, fun W hW hstable => P.irreducible.2 W hW ?_⟩
    intro g x hx
    rw [← inv_smul_splitTwistAction P a g x]
    exact W.smul_mem _ (hstable g x hx)
  admissible := splitTwistAdmissible P a
  lie := splitTwistLie P a
  isGKModule := splitTwistGK P a
  differentiates := splitTwistDifferentiates P a

/-- A multiplier twist agrees with the original action on the full norm-one group. -/
theorem twistSplitMultiplier_action_normOne (g : G₁) (x : P.Space) :
    (P.twistSplitMultiplier a).action g.val x = P.action g.val x := by
  change splitTwistAction P a g.val x = _
  rw [splitTwistAction_apply, splitMultiplierCharacter_normOne, Units.val_one, one_smul]

/-- Temperedness is preserved by twisting the split centre. -/
theorem isTempered_twistSplitMultiplier {μ : Measure G₁} (hP : P.IsTempered μ) :
    (P.twistSplitMultiplier a).IsTempered μ := by
  refine ⟨?_, ?_⟩
  · intro g x y
    simpa only [twistSplitMultiplier_action_normOne] using hP.1 g x y
  · intro p hp x y
    simpa only [twistSplitMultiplier_action_normOne, splitTwistFiniteEquiv_val] using
      hP.2 p hp (splitTwistFiniteEquiv P a x) (splitTwistFiniteEquiv P a y)

/-- The integrated action on the norm-one group has the same trace after a multiplier twist. -/
theorem hasTrace_twistSplitMultiplier_iff {μ : Measure G₁} {f : G → ℂ} {t : ℂ} :
    (P.twistSplitMultiplier a).HasTrace μ f t ↔ P.HasTrace μ f t := by
  unfold HasTrace
  simp only [twistSplitMultiplier_action_normOne]
  rfl

/-- The full central character is multiplied by the character of the twist. -/
theorem hasCentralCharacter_twistSplitMultiplier {ξ : Subgroup.center G →* ℂˣ}
    (hξ : HasCentralCharacter σ₀ P.linearAction ξ) :
    HasCentralCharacter σ₀ (P.twistSplitMultiplier a).linearAction
      (((s a).comp (Subgroup.center G).subtype) * ξ) := by
  intro z x
  change (s a z.val : ℂ) • P.action z.val x =
    ((s a z.val * ξ z : ℂˣ) : ℂ) • x
  have hz : P.action z.val x = (ξ z : ℂ) • x := hξ z x
  rw [hz, smul_smul, Units.val_mul]

end RealRepresentation

end Langlands.Shimura.KottwitzReal
