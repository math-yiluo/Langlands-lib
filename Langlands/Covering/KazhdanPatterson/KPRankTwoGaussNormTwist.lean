import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletConvergenceProof

/-! # Norm twists of the rank-two Gauss sum character -/

noncomputable section

set_option autoImplicit false

open Langlands.GaloisCohomology (mem_unitsPow)
open Langlands.Global
open scoped NumberField NNReal

namespace Langlands.KazhdanPatterson

universe u

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

local notation "LocalPowers" => KPGaussLocalPowerGroup K S n
local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

private theorem gaussLocalAbsoluteValue_pos (a : LocalPowers) :
    0 < kpGaussLocalAbsoluteValue a := by
  rw [kpGaussLocalAbsoluteValue]
  exact mul_pos
    (Finset.prod_pos fun v _ => norm_pos_iff.mpr (a.1 v).val.ne_zero)
    (Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (a.2 w).val.ne_zero) _)

private theorem gaussLocalAbsoluteValue_mul (a b : LocalPowers) :
    kpGaussLocalAbsoluteValue (a * b) =
      kpGaussLocalAbsoluteValue a * kpGaussLocalAbsoluteValue b := by
  classical
  simp only [kpGaussLocalAbsoluteValue, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    MulMemClass.coe_mul, Units.val_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
  ac_rfl

private theorem continuous_gaussLocalAbsoluteValue :
    Continuous (kpGaussLocalAbsoluteValue (K := K) (S := S) (n := n)) := by
  classical
  unfold kpGaussLocalAbsoluteValue
  apply Continuous.mul
  · apply continuous_finsetProd
    intro v _
    exact continuous_norm.comp (Units.continuous_val.comp
      (continuous_subtype_val.comp ((continuous_apply v).comp continuous_fst)))
  · apply continuous_finsetProd
    intro w _
    exact (continuous_norm.comp (Units.continuous_val.comp
      (continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd)))).pow _

private def gaussLocalNormTwistHom (s : ℂ) : LocalPowers →* ℂ where
  toFun a := kpGaussLocalNormTwist a s
  map_one' := by
    classical
    simp [kpGaussLocalNormTwist, kpGaussLocalAbsoluteValue]
  map_mul' a b := by
    simp only [kpGaussLocalNormTwist, gaussLocalAbsoluteValue_mul,
      Real.log_mul (gaussLocalAbsoluteValue_pos a).ne' (gaussLocalAbsoluteValue_pos b).ne',
      Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem continuous_gaussLocalNormTwistHom (s : ℂ) :
    Continuous (gaussLocalNormTwistHom (K := K) (S := S) (n := n) s) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_gaussLocalAbsoluteValue.log (fun a => (gaussLocalAbsoluteValue_pos a).ne'))))

private def gaussLocalNormTwistCharacter (s : ℂ) : LocalPowers →ₜ* ℂˣ where
  toMonoidHom := (gaussLocalNormTwistHom s).toHomUnits
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_gaussLocalNormTwistHom s,
      (continuous_gaussLocalNormTwistHom s).comp continuous_inv⟩

private theorem gaussLocalAbsoluteValue_on_modulusUnit (a : kpGaussModulusUnits S n) :
    kpGaussLocalAbsoluteValue
        (kpGaussLocalPowerDiagonal
          ⟨Units.map (algebraMap (R[S]) K).toMonoidHom a.val, a.property⟩) = 1 := by
  classical
  let c : KPGaussModulus K S n :=
    ⟨Units.map (algebraMap (R[S]) K).toMonoidHom a.val, a.val.val.property, a.property⟩
  change kpGaussLocalAbsoluteValue (kpGaussLocalPowerDiagonal ⟨c.val, c.property.2⟩) = 1
  rw [KPRankTwoGaussSummability.kpGaussLocalAbsoluteValue_diagonal]
  have hempty : KPRankTwoGaussFactor.divisorPlaces S c.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvS, hvlt⟩ := KPRankTwoGaussFactor.mem_divisorPlaces.mp hv
    have heq : v.valuation K (c.val : K) = 1 :=
      Set.unit_valuation_eq_one (S : Set (FinitePlace K)) K
        ((Set.unitEquivUnitsInteger (S : Set (FinitePlace K)) K).symm a.val) hvS
    exact (ne_of_lt hvlt) heq
  rw [hempty, Finset.prod_empty]

/-- The character `φ_s(a) = φ(a) |a|^(-s)` on the local power groups. -/
def KPGaussSeriesCharacter.normTwist (φ : KPGaussSeriesCharacter K S n) (s : ℂ) :
    KPGaussSeriesCharacter K S n where
  localCharacter := φ.localCharacter * gaussLocalNormTwistCharacter s
  trivial_on_units a := by
    apply Units.ext
    change (φ.localCharacter _ : ℂ) * kpGaussLocalNormTwist _ s = 1
    rw [φ.trivial_on_units a, Units.val_one, one_mul, kpGaussLocalNormTwist,
      gaussLocalAbsoluteValue_on_modulusUnit a, Real.log_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]

@[simp] theorem KPGaussSeriesCharacter.normTwist_apply
    (φ : KPGaussSeriesCharacter K S n) (s : ℂ) (a : LocalPowers) :
    ((φ.normTwist s).localCharacter a : ℂ) =
      (φ.localCharacter a : ℂ) * kpGaussLocalNormTwist a s := rfl

/-- Twisting by `|·|^(-s)` increases the absolute exponent by `Re s`. -/
theorem KPGaussSeriesCharacter.HasAbsoluteExponent.normTwist {φ : KPGaussSeriesCharacter K S n}
    {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ) (s : ℂ) :
    (φ.normTwist s).HasAbsoluteExponent (σ + s.re) := by
  intro a
  rw [KPGaussSeriesCharacter.normTwist_apply, norm_mul, hφ a, kpGaussLocalNormTwist,
    Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, mul_comm (-s.re) (Real.log (kpGaussLocalAbsoluteValue a)),
    ← Real.rpow_def_of_pos (gaussLocalAbsoluteValue_pos a)]
  change kpGaussLocalAbsoluteValue a ^ (-σ) * kpGaussLocalAbsoluteValue a ^ (-s.re) =
    kpGaussLocalAbsoluteValue a ^ (-(σ + s.re))
  rw [← Real.rpow_add (gaussLocalAbsoluteValue_pos a)]
  congr 1
  ring

private theorem normPower_infiniteComponent (z : ℂ) (w : InfinitePlace K)
    (a : (InfiniteCompletion K w)ˣ) :
    ((HeckeCharacter.normPower K z).infiniteComponent w a : ℂ) =
      Complex.exp (z * (Real.log (‖a.val‖ ^ w.mult) : ℂ)) := by
  change (HeckeCharacter.normPower K z (infiniteClassInclusion K w a) : ℂ) = _
  rw [HeckeCharacter.normPower_apply, IdeleAbsoluteValue.coe_ideleClass_infiniteClassInclusion]

private theorem normPower_prod_components (s : ℂ)
    (a : (v : ↥S) → (FiniteCompletion K v.val)ˣ)
    (b : (w : InfinitePlace K) → (InfiniteCompletion K w)ˣ) :
    (∏ v : ↥S, ((HeckeCharacter.normPower K (-(n : ℂ) * s)).finiteComponent v.val (a v) : ℂ)) *
      (∏ w : InfinitePlace K, ((HeckeCharacter.normPower K (-(n : ℂ) * s)).infiniteComponent w
        (b w) : ℂ)) =
      kpGaussLocalNormTwist ((fun v => ⟨a v ^ n, mem_unitsPow.mpr ⟨a v, rfl⟩⟩,
        fun w => ⟨b w ^ n, mem_unitsPow.mpr ⟨b w, rfl⟩⟩) : LocalPowers) s := by
  classical
  simp only [HeckeCharacter.normPower_finiteComponent, normPower_infiniteComponent,
    ← Complex.exp_sum, ← Complex.exp_add, ← Finset.mul_sum, ← mul_add,
    kpGaussLocalNormTwist, kpGaussLocalAbsoluteValue, Units.val_pow_eq_pow_val, norm_pow]
  congr 1
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (a v).ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun w _ =>
      pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (b w).ne_zero))),
    Real.log_prod (fun v _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (a v).ne_zero)),
    Real.log_prod (fun w _ => pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (b w).ne_zero)))]
  simp only [Real.log_pow, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  have hfinite : (∑ v : ↥S, (n : ℂ) * (Real.log ‖(a v).val‖ : ℂ)) =
      (n : ℂ) * ∑ v : ↥S, (Real.log ‖(a v).val‖ : ℂ) := (Finset.mul_sum _ _ _).symm
  have hinfinite : (∑ w : InfinitePlace K,
      (w.mult : ℂ) * ((n : ℂ) * (Real.log ‖(b w).val‖ : ℂ))) =
      (n : ℂ) * ∑ w : InfinitePlace K, (w.mult : ℂ) * (Real.log ‖(b w).val‖ : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hfinite, hinfinite]
  ring

/-- Pullback by the local `n`-th power maps twists a Hecke extension by `|·|^(-n s)`. -/
theorem KPGaussSeriesCharacter.IsHeckeExtension.normTwist
    {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}
    (hχ : φ.IsHeckeExtension χ) (s : ℂ) :
    (φ.normTwist s).IsHeckeExtension (χ * HeckeCharacter.normPower K (-(n : ℂ) * s)) := by
  classical
  refine ⟨fun v hv a ha => ?_, fun a b => ?_⟩
  · rw [HeckeCharacter.finiteComponent_mul, ContinuousMonoidHom.mul_apply, hχ.1 v hv a ha,
      HeckeCharacter.normPower_isUnramifiedAt K _ v a ha, one_mul]
  · apply Units.ext
    simp only [HeckeCharacter.finiteComponent_mul, HeckeCharacter.infiniteComponent_mul,
      ContinuousMonoidHom.mul_apply, Finset.prod_mul_distrib, Units.val_mul, Units.coe_prod]
    rw [mul_mul_mul_comm, ← Units.coe_prod, ← Units.coe_prod, ← Units.val_mul, hχ.2 a b,
      KPGaussSeriesCharacter.normTwist_apply, normPower_prod_components]
    rfl

variable [NeZero n]

/-- Twisting a character multiplies every Dirichlet coefficient by the norm twist of its modulus. -/
theorem kpGaussDirichletTerm_normTwist (hζ : (primitiveRoots n K).Nonempty)
    (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : R[S]) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X) (s : ℂ)
    (c : KPGaussModulusClass K S n) :
    kpGaussDirichletTerm hζ ε ψ X (φ.normTwist s) T c =
      kpGaussDirichletTerm hζ ε ψ X φ T c *
        kpGaussLocalNormTwist (kpGaussLocalPowerDiagonal ⟨c.out.val, c.out.property.2⟩) s := by
  simp [kpGaussDirichletTerm, KPGaussSeriesCharacter.onDiagonal, mul_assoc]

/-- The distinguished pole character is the character whose norm-twisted Hecke extension
is the power `|·|^(-n-1)`. -/
theorem KPGaussSeriesCharacter.IsHeckeExtension.poleCharacter_of_normTwist
    {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K} (hχ : φ.IsHeckeExtension χ)
    {s : ℂ} (h : χ * HeckeCharacter.normPower K (-(n : ℂ) * s) =
      HeckeCharacter.normPower K (-(n : ℂ) - 1)) (a : LocalPowers) :
    (φ.localCharacter a : ℂ) * kpGaussLocalNormTwist a s =
      kpGaussLocalNormTwist a (1 + 1 / (n : ℂ)) := by
  classical
  have ht := hχ.normTwist s
  rw [h] at ht
  choose b hb using fun v : ↥S => mem_unitsPow.mp (a.1 v).property
  choose c hc using fun w : InfinitePlace K => mem_unitsPow.mp (a.2 w).property
  have ha : a = ((fun v => ⟨b v ^ n, mem_unitsPow.mpr ⟨b v, rfl⟩⟩,
      fun w => ⟨c w ^ n, mem_unitsPow.mpr ⟨c w, rfl⟩⟩) : LocalPowers) :=
    Prod.ext (funext fun v => Subtype.ext (hb v).symm) (funext fun w => Subtype.ext (hc w).symm)
  have hk := congrArg (fun z : ℂˣ => (z : ℂ)) (ht.2 b c)
  change _ = ((φ.normTwist s).localCharacter ((fun v => ⟨b v ^ n, mem_unitsPow.mpr ⟨b v, rfl⟩⟩,
    fun w => ⟨c w ^ n, mem_unitsPow.mpr ⟨c w, rfl⟩⟩) : LocalPowers) : ℂ) at hk
  rw [ha, ← KPGaussSeriesCharacter.normTwist_apply, ← hk,
    Units.val_mul, Units.coe_prod, Units.coe_prod]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have he : -(n : ℂ) - 1 = -(n : ℂ) * (1 + 1 / (n : ℂ)) := by
    field_simp [hn]
    ring
  rw [he, normPower_prod_components]

end Langlands.KazhdanPatterson
