import Langlands.Global.Arithmetic.HarrisSetup
import Langlands.Global.CMType
import Langlands.Global.Factors.HeckeArchimedeanComponents
import Langlands.Global.RationalIdeleSignExtension
import Langlands.HarmonicAnalysis.ArchimedeanCharacterParameters

/-! # Algebraicity from the real scalar weight in the imaginary quadratic case -/

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.HarmonicAnalysis
open HeckeFunctionalEquation (complexCompletionCharacter)

local notation "realUnit" => RationalIdeleSign.complexOfRealUnit

/-- If the restriction to real units is an integral power, a continuous
character of the complex units has integral holomorphic and antiholomorphic exponents. -/
theorem exists_complexCharacter_of_realScalarWeight (η : ℂˣ →ₜ* ℂˣ) (e : ℕ)
    (he : ∀ t : ℝˣ, η (realUnit t) = realUnit t ^ e) :
    ∃ p q : ℤ, η = InfinityType.complexCharacter p q := by
  have hc : Continuous Circle.toUnits := by
    apply Continuous.of_coeHom_comp
    exact continuous_subtype_val
  obtain ⟨k, hk⟩ := exists_zpow_of_continuous_circle_mul
    (fun z : Circle => (η (Circle.toUnits z) : ℂ))
    (Units.continuous_val.comp (η.continuous.comp hc))
    (by simp) (by intro x y; simp [map_mul]) (fun x => (η (Circle.toUnits x)).ne_zero)
  have hminus : Circle.toUnits (-1 : Circle) = realUnit (-1 : ℝˣ) := by
    apply Units.ext
    change (-1 : ℂ) = (((-1 : ℝ) : ℂ))
    simp
  have hsign : (-1 : ℂ) ^ k = (-1 : ℂ) ^ e := by
    calc
      (-1 : ℂ) ^ k = (η (Circle.toUnits (-1)) : ℂ) := (hk (-1)).symm
      _ = _ := by
        rw [hminus, he, Units.val_pow_eq_pow_val]
        change (↑(-1 : ℝ) : ℂ) ^ e = _
        simp
  have hparity : Even ((e : ℤ) + k) := by
    have hpow : (-1 : ℂ) ^ ((e : ℤ) + k) = 1 := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hsign, zpow_natCast,
        ← pow_add, ← two_mul, pow_mul]
      norm_num
    by_contra hn
    norm_num [neg_one_zpow_eq_ite, hn] at hpow
  obtain ⟨p, hp⟩ := hparity
  let q : ℤ := (e : ℤ) - p
  have hsum : p + q = (e : ℤ) := by dsimp [q]; omega
  have hdiff : p + -q = k := by dsimp [q]; omega
  refine ⟨p, q, ContinuousMonoidHom.ext fun z => ?_⟩
  have hcircle (u : Circle) : η (Circle.toUnits u) =
      InfinityType.complexCharacter p q (Circle.toUnits u) := by
    have hconj : star (Circle.toUnits u) = (Circle.toUnits u)⁻¹ := by
      apply Units.ext
      exact (Circle.coe_inv_eq_conj u).symm
    rw [InfinityType.complexCharacter_apply, hconj, inv_zpow, ← zpow_neg, ← zpow_add, hdiff]
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val]
    exact hk u
  have hreal (t : ℝˣ) : η (realUnit t) = InfinityType.complexCharacter p q (realUnit t) := by
    have hconj : star (realUnit t) = realUnit t :=
      Units.ext (Complex.conj_ofReal (t : ℝ))
    rw [InfinityType.complexCharacter_apply, hconj, ← zpow_add, hsum, zpow_natCast, he]
  have hr : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.ne_zero
  let t : ℝˣ := Units.mk0 ‖(z : ℂ)‖ hr
  let u : Circle := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    simp⟩
  have hz : Circle.toUnits u * realUnit t = z := by
    apply Units.ext
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr)
  rw [← hz, map_mul, map_mul, hcircle, hreal]

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L]

/-- A Hecke character of an imaginary quadratic field whose restriction to
real archimedean scalars is an integral power is algebraic. -/
theorem isAlgebraic_of_quadratic_realScalarWeight (χ : HeckeCharacter L) (e : ℕ)
    (he : ∀ t : ℝˣ, χ.atInfinity
      (Units.map (PositiveRealIdeles.infiniteRealEmbedding L).toMonoidHom t) = realUnit t ^ e) :
    IsAlgebraic χ := by
  classical
  let i := CMType.realPlaceEquiv (K := L) ℚ
  let : Subsingleton (InfinitePlace L) :=
    ⟨fun v w => i.injective (Subsingleton.elim (i v) (i w))⟩
  let : DecidableEq (InfinitePlace L) := Classical.decEq _
  let w := i.symm Rat.infinitePlace
  have hcomplex : w.IsComplex := IsTotallyComplex.isComplex w
  let η := complexCompletionCharacter hcomplex (χ.infiniteComponent w)
  have hcoord (x : (InfiniteAdeles L)ˣ) :
      η (InfinityType.coordinate w x) = χ.atInfinity x := by
    have hx : Units.map (InfiniteAdeleRing.ofCompletion w)
        (Units.map (ringEquivComplexOfIsComplex hcomplex).symm.toMonoidHom
          (InfinityType.coordinate w x)) = x := by
      apply Units.ext
      funext v
      have hv : v = w := Subsingleton.elim v w
      subst v
      change InfiniteAdeleRing.ofCompletion w
        ((ringEquivComplexOfIsComplex hcomplex).symm (extensionEmbedding w (x.val w))) w = x.val w
      rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_same]
      exact (ringEquivComplexOfIsComplex hcomplex).symm_apply_apply _
    change χ.onIdeles (infiniteIdelesInclusion L (Units.map (InfiniteAdeleRing.ofCompletion w)
        (Units.map (ringEquivComplexOfIsComplex hcomplex).symm.toMonoidHom
          (InfinityType.coordinate w x)))) = χ.onIdeles (infiniteIdelesInclusion L x)
    rw [hx]
  have hη (t : ℝˣ) : η (realUnit t) = realUnit t ^ e := by
    let x := Units.map (PositiveRealIdeles.infiniteRealEmbedding L).toMonoidHom t
    have hx : InfinityType.coordinate w x = realUnit t :=
      Units.ext (PositiveRealIdeles.extensionEmbedding_realEmbedding L w t.val)
    exact (congrArg η hx.symm).trans ((hcoord x).trans (he t))
  obtain ⟨p, q, hpq⟩ := exists_complexCharacter_of_realScalarWeight η e hη
  let a : InfinityType L := fun f => if f = w.embedding then p else q
  have hw : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := by
    intro h
    exact (InfinitePlace.isComplex_mk_iff.mp
      (IsTotallyComplex.isComplex (InfinitePlace.mk w.embedding))) (ComplexEmbedding.isReal_iff.mpr h)
  refine ⟨a, ContinuousMonoidHom.ext fun x => ?_⟩
  change χ.atInfinity x = InfinityType.toCharacter a x
  rw [← hcoord x, hpq, InfinityType.toCharacter_apply, Fintype.prod_subsingleton _ w]
  simp [a, hw]

end Langlands.Global.Harris
