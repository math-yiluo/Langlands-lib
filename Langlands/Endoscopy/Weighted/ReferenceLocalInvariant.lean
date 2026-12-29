import Langlands.Endoscopy.Weighted.ReferenceContinuousTransport
import Langlands.Endoscopy.Weighted.LatticeExponential
import Langlands.ClassFieldTheory.Local.SeparableLocalInvariant

/-! # Local invariant of the continuous reference class -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open ClassFieldTheory.Local BrauerComparison LocalDuality groupCohomology

/-- The positive exponential on rational classes modulo the integers. -/
def rationalPhase : RationalModIntegers →+ Additive ℂˣ :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    (LatticeExponential.phase.comp (algebraMap ℚ ℂ).toAddMonoidHom) (by
      apply AddSubgroup.zmultiples_le.mpr
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe]
      apply Additive.toMul.injective
      apply Units.ext
      change periodExp (algebraMap ℚ ℂ 1) = 1
      rw [map_one,periodExp,mul_one,Complex.exp_two_pi_mul_I])

theorem rationalPhase_spec (r : RationalModIntegers) : HasPhase r (rationalPhase r).toMul := by
  rintro q rfl
  rfl

theorem rationalPhase_injective : Function.Injective rationalPhase := by
  refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk_surjective r
  change rationalClass q = 0
  have he := rationalPhase_spec _ q (show rationalClass q = _ from rfl)
  change rationalPhase (rationalClass q) = 0 at hr
  rw [hr] at he
  change Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) = 1 at he
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hh := (mul_left_cancel₀ hn (hk.trans (mul_comm _ _))).symm
  apply (ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff q).mpr
  exact ⟨k, by exact_mod_cast hh⟩

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Evaluate a degree-two class on the separable closure by the absolute
local invariant and the positive exponential. -/
def localPhase : separableH2 F →+ Additive ℂˣ :=
  rationalPhase.comp (separableLocalInvariant F).toAddMonoidHom

theorem localPhase_injective : Function.Injective (localPhase F) :=
  rationalPhase_injective.comp (separableLocalInvariant F).injective

theorem localPhase_spec (c : separableH2 F) :
    HasPhase (separableLocalInvariant F c) (localPhase F c).toMul := rationalPhase_spec _

namespace WordPair
variable {F} {W H : Type} [Group W] [Group H]
  [MulDistribMulAction W (SeparableClosure F)ˣ] [MulDistribMulAction H (SeparableClosure F)ˣ]
  {π : W →* Gal(SeparableClosure F/F)} {q : H →* Gal(SeparableClosure F/F)}
  (d : IsWeilProjection π) (d' : IsWeilProjection q)
  (ha : ∀ (w : W) (a : (SeparableClosure F)ˣ), Units.map (π w).toMonoidHom a = w • a)
  (hb : ∀ (g : H) (a : (SeparableClosure F)ˣ), Units.map (q g).toMonoidHom a = g • a)
  {ι : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {κ : H2 (Rep.ofMulDistribMulAction H (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  (P : WordPair W (SeparableClosure F)ˣ ι) {T : WordPair H (SeparableClosure F)ˣ κ}
  (r : LocalLogs π P.X P.p P.x P.z) (s : LocalLogs q T.X T.p T.x T.z)

/-- Scalar of the reference words computed from the continuous class. -/
def arithmeticScalar : ℂˣ := (localPhase F (P.continuousValue d ha r)).toMul

theorem arithmeticScalar_eq_one : P.arithmeticScalar d ha r = 1 ↔ P.continuousValue d ha r = 0 := by
  change (localPhase F (P.continuousValue d ha r)).toMul = Additive.toMul (0 : Additive ℂˣ) ↔ _
  rw [Additive.toMul.injective.eq_iff, ← map_zero (localPhase F), (localPhase_injective F).eq_iff]

variable {P}

theorem OverGalois.scalar_eq (m : OverGalois π q P T) :
    P.arithmeticScalar d ha r = T.arithmeticScalar d' hb s := by
  unfold arithmeticScalar
  rw [m.continuous_eq d d' ha hb r s]

include hb s in
theorem OverGalois.scalar_one (m : OverGalois π q P T) (a : T.U)
    (h : T.X.regular (T.x * T.X.boundary a).1) (u : (T.translate a h).Unramified)
    (he : u.degree = d'.degree) (hu : (T.translate a h).IntegralAt d'.φ) :
    P.arithmeticScalar d ha r = 1 := by
  rw [m.scalar_eq d d' ha hb r s, T.arithmeticScalar_eq_one]
  exact T.continuous_shift_zero d' hb s a h u he hu

end WordPair
end Langlands.Endoscopy.Weighted.WeylCup
