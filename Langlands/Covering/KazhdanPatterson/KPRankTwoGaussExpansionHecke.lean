import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionIndex
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLFunction
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussHeckeExtension

/-! # The Hecke extension of the Gauss sum character and the root-power character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped NumberField NNReal

attribute [local instance] trivialCoefficientAction

universe u

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Norm

variable {K : Type u} [Field K] [NumberField K]

theorem norm_eq_one_of_mem_integerUnits (v : FinitePlace K) {a : (FiniteCompletion K v)ˣ}
    (ha : a ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    ‖(a : FiniteCompletion K v)‖ = 1 := by
  have h1 : Valued.v (a : FiniteCompletion K v) ≤ 1 := ha.1
  have h2 : Valued.v ((a⁻¹ : (FiniteCompletion K v)ˣ) : FiniteCompletion K v) ≤ 1 := ha.2
  have hmul : Valued.v (a : FiniteCompletion K v) *
      Valued.v ((a⁻¹ : (FiniteCompletion K v)ˣ) : FiniteCompletion K v) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hv : Valued.v (a : FiniteCompletion K v) = 1 := by
    by_contra hne
    have hlt := mul_lt_one_of_lt_of_le (lt_of_le_of_ne h1 hne) h2
    rw [hmul] at hlt
    exact lt_irrefl _ hlt
  rw [NumberField.FinitePlace.norm_def, hv, map_one, NNReal.coe_one]

theorem infiniteComponent_normPower_apply (s : ℂ) (w : InfinitePlace K)
    (b : (InfiniteCompletion K w)ˣ) :
    ((HeckeCharacter.normPower K s).infiniteComponent w b : ℂ) =
      Complex.exp (s * ((Real.log (‖(b : InfiniteCompletion K w)‖ ^ w.mult) : ℝ) : ℂ)) := by
  change (HeckeCharacter.normPower K s (ideleClassMap K (infiniteIdeleInclusion K w b)) : ℂ) = _
  rw [HeckeCharacter.normPower_apply]
  rw [show ((IdeleAbsoluteValue.ideleClass K (ideleClassMap K (infiniteIdeleInclusion K w b)) :
    ℝ≥0) : ℝ) = ‖(b : InfiniteCompletion K w)‖ ^ w.mult from
      IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion (F := K) w b]

theorem normPower_neg_natCast (m : ℕ) :
    HeckeCharacter.normPower K (-(m : ℂ)) = (HeckeCharacter.normPower K (m : ℂ))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← HeckeCharacter.normPower_add, add_neg_cancel, HeckeCharacter.normPower_zero]

theorem ofReal_zpow_eq_exp {r : ℝ} (hr : 0 < r) (k : ℤ) :
    (((r ^ k : ℝ)) : ℂ) = Complex.exp ((k : ℂ) * ((Real.log r : ℝ) : ℂ)) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
  push_cast
  ring_nf

end Norm

section RootPower

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
    (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S) (A : ArithData (D₀) P)

include hcoeff in
/-- **The root-power character is unramified outside `S`.** -/
theorem isUnramifiedAt_rootPower {v : FinitePlace K} (hv : v ∉ S) : A.χ.IsUnramifiedAt v := by
  intro a ha
  have ha1 := norm_eq_one_of_mem_integerUnits v ha
  obtain ⟨b, hb⟩ : ∃ b : (KTheory.placeCompletion K (.inl v))ˣ,
      Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom b = a :=
    ⟨Units.map (finitePlaceCompletionRingEquiv v).symm.toMonoidHom a,
      Units.ext ((finitePlaceCompletionRingEquiv v).apply_symm_apply _)⟩
  have heb : ‖finitePlaceCompletionRingEquiv v (b : KTheory.placeCompletion K (.inl v))‖ = 1 := by
    rw [← ha1, ← hb]
    rfl
  have hb1 : ‖(id (b : KTheory.placeCompletion K (.inl v)) :
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion)‖ = 1 := by
    rw [← heb]
    exact ((finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
      (map_zero (finitePlaceCompletionRingHom v)) _).symm
  have hbU : b ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units := by
    refine ⟨(mem_kpNumberFieldIntegralRings_iff_norm v _).mpr hb1.le,
      (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr ?_⟩
    have : ‖(id ((b⁻¹ : (KTheory.placeCompletion K (.inl v))ˣ) :
        KTheory.placeCompletion K (.inl v)) : (NumberField.HeightOneSpectrum.adicAbv K v).Completion)‖
          = 1 := by
      rw [show (id ((b⁻¹ : (KTheory.placeCompletion K (.inl v))ˣ) :
          KTheory.placeCompletion K (.inl v)) : (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
          = (id (b : KTheory.placeCompletion K (.inl v)) :
            (NumberField.HeightOneSpectrum.adicAbv K v).Completion)⁻¹ from Units.val_inv_eq_inv_val b,
        norm_inv, hb1, inv_one]
    exact this.le
  have hL := diagLift_mem_liftedLevel (D₀) (.inl v) (P.L.tameAway v hv) (pow_mem hbU n)
  have hT := diagLift_npow_mem_localTorus hζ hc ρ hJ s hs hcoeff S (.inl v) b
  have h1 := weight_eq_one_of_mem_liftedLevel (D₀) S P.hB P.ωStar P.L P.hL hv hL hT
  have h2 := weight_diagLift_npow_inl hζ hc ρ hJ s hs hcoeff P A v b
  rw [h1, hb, heb, Complex.ofReal_one, one_pow, mul_one] at h2
  exact Units.ext h2.symm

include hcoeff in
/-- **The Hecke extension of `φ`.** The character `χ⁻¹ |·|^{-n}` is a Hecke extension of `φ`. -/
theorem isHeckeExtension_rootPower :
    A.φ.IsHeckeExtension (A.χ⁻¹ * HeckeCharacter.normPower K (-(n : ℂ))) := by
  classical
  refine ⟨fun v hv a ha => ?_, fun a b => ?_⟩
  · have h1 := isUnramifiedAt_rootPower hζ hc ρ hJ s hs hcoeff P A hv a ha
    have hN : (HeckeCharacter.normPower K (-(n : ℂ))).finiteComponent v a = 1 :=
      Units.ext ((finiteComponent_normPower_apply _ v a).trans (by
        rw [norm_eq_one_of_mem_integerUnits v ha, Real.log_one, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, Units.val_one]))
    change (A.χ.finiteComponent v a)⁻¹ *
      (HeckeCharacter.normPower K (-(n : ℂ))).finiteComponent v a = 1
    rw [h1, hN, inv_one, mul_one]
  · have h := A.hφ a b
    apply Units.ext
    refine Eq.trans ?_ h.symm
    rw [Units.val_mul, Units.coe_prod, Units.coe_prod]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      change (((A.χ.finiteComponent v.val (a v))⁻¹ *
        (HeckeCharacter.normPower K (-(n : ℂ))).finiteComponent v.val (a v) : ℂˣ) : ℂ) = _
      rw [Units.val_mul, finiteComponent_normPower_apply,
        ofReal_zpow_eq_exp (norm_pos_iff.mpr (a v).ne_zero)]
      push_cast
      ring_nf
    · refine Finset.prod_congr rfl fun w _ => ?_
      change (((A.χ.infiniteComponent w (b w))⁻¹ *
        (HeckeCharacter.normPower K (-(n : ℂ))).infiniteComponent w (b w) : ℂˣ) : ℂ) = _
      have hpos : 0 < ‖((b w : (InfiniteCompletion K w)ˣ) : InfiniteCompletion K w)‖ :=
        norm_pos_iff.mpr (b w).ne_zero
      rw [Units.val_mul, infiniteComponent_normPower_apply, Real.log_pow,
        ofReal_zpow_eq_exp hpos]
      push_cast
      ring_nf

include hcoeff in
/-- **The finite `L`-factor of the expansion.** The value `L_f(χ_φ⁻¹, 1 - n)` of the finite
`L`-function of the inverse of the Hecke extension of `φ` is `L_f(χ, 1)`, the inverse of the
reciprocal Euler product of the root-power character at `1`. -/
theorem kpGaussFiniteHeckeLFunction_heckeExtension (hS : IsPrincipalIdealRing R[K, S])
    (χφ : {χ' : HeckeCharacter K // A.φ.IsHeckeExtension χ'}) :
    kpGaussFiniteHeckeLFunction χφ.val⁻¹ (1 - (n : ℂ)) =
      (HeckeEulerProduct.inverseEulerProduct A.χ 1)⁻¹ := by
  have := hS
  have heq : χφ.val = A.χ⁻¹ * HeckeCharacter.normPower K (-(n : ℂ)) :=
    KPRankTwoGaussHecke.eq_of_isHeckeExtension χφ.2
      (isHeckeExtension_rootPower hζ hc ρ hJ s hs hcoeff P A)
  have hinv : χφ.val⁻¹ = A.χ * HeckeCharacter.normPower K (n : ℂ) := by
    apply ContinuousMonoidHom.ext
    intro x
    have h1 : χφ.val x = (A.χ x)⁻¹ * HeckeCharacter.normPower K (-(n : ℂ)) x := by
      rw [heq]
      rfl
    have h2 : HeckeCharacter.normPower K (-(n : ℂ)) x =
        (HeckeCharacter.normPower K (n : ℂ) x)⁻¹ := by
      rw [normPower_neg_natCast]
      rfl
    change (χφ.val x)⁻¹ = A.χ x * HeckeCharacter.normPower K (n : ℂ) x
    rw [h1, h2, mul_inv_rev, inv_inv, inv_inv, mul_comm]
  have hβ : ∀ v : FinitePlace K,
      ‖((A.χ.finiteComponent v (LocalFactor.PadicAbelian.uniformizerUnit
        (CompletionPadic.topologicalData v)) : ℂˣ) : ℂ)‖ =
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-((n : ℝ) * (A.σφ - 1))) :=
    fun v => HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles
      (fun x => norm_onIdeles_eq A.φ A.hφ A.hσ x) v
  have hβ0 : 0 < (n : ℝ) * (A.σφ - 1) := by
    have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
    have := A.hσ1
    nlinarith
  rw [hinv]
  exact kpGaussFiniteHeckeLFunction_mul_normPower A.χ hβ hβ0 n

end RootPower

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
