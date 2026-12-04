import Langlands.Covering.KazhdanPatterson.KPRegularizedIntertwiner
import Langlands.Covering.KazhdanPatterson.KPUnramifiedSections
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomProof
import Langlands.Representation.AffineGeneric.Decomposition
import Langlands.Covering.KazhdanPatterson.KPExceptionalKernelStatement

/-! # The composite of the two regularized operators of a simple reflection is a scalar -/

noncomputable section

open CategoryTheory MeasureTheory
open scoped NNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation simpleReflection upperUnipotent)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits exponent torus)
open GeneralLinear.PositiveSpherical (transvectionUnit lt_of_succ ne_of_succ)
open GeneralLinear.BlockShape (singletons)
open Conductor.UnramifiedPrincipalSeries (ord)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### The Iwasawa multiplier and simple reflections -/

section Linear

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) {m : ℕ}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A transvection with integral entry is an integral matrix. -/
theorem transvectionUnit_mem_integralSubgroup {i j : Fin (m + 1)} (hij : i ≠ j) {c : F}
    (hc : c ∈ (ValuativeRel.valuation F).integer) :
    transvectionUnit i j hij c ∈
      Conductor.integralSubgroup (ValuativeRel.valuation F).integer m := by
  rw [Conductor.mem_integralSubgroup]
  refine ⟨fun a b => GeneralLinear.Iwasawa.transvection_mem _ i j hc a b, fun a b => ?_⟩
  rw [GeneralLinear.PositiveSpherical.transvectionUnit_inv]
  exact GeneralLinear.Iwasawa.transvection_mem _ i j (neg_mem hc) a b

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpUnramifiedIwasawaMultiplier_one (z : Fin (m + 1) → ℂˣ) :
    kpUnramifiedIwasawaMultiplier hϖ z 1 = 1 := by
  have h1 : torus ϖ (0 : Fin (m + 1) → ℤ) = 1 := by
    rw [torus]
    convert map_one (diagonalUnits (F := F) (m := m + 1))
    simp
  simp only [kpUnramifiedIwasawaMultiplier, ← h1, GeneralLinear.Iwasawa.exponent_torus hϖ,
    Pi.zero_apply, zpow_zero, Finset.prod_const_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpUnramifiedIwasawaMultiplier_diagonalUnits (z : Fin (m + 1) → ℂˣ)
    (t : Fin (m + 1) → Fˣ) :
    kpUnramifiedIwasawaMultiplier hϖ z (diagonalUnits t) = kpUnramifiedDiagonalCharacter hϖ z t := by
  have h := kpUnramifiedIwasawaMultiplier_diagonalUnits_mul hϖ z t 1
  rwa [mul_one, kpUnramifiedIwasawaMultiplier_one, mul_one] at h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpUnramifiedIwasawaMultiplier_of_mem (z : Fin (m + 1) → ℂˣ) {x : GeneralLinear (m + 1) F}
    (hx : x ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer m) :
    kpUnramifiedIwasawaMultiplier hϖ z x = 1 := by
  have h := kpUnramifiedIwasawaMultiplier_mul_integral hϖ z 1 hx
  rwa [one_mul, kpUnramifiedIwasawaMultiplier_one] at h

variable {k k' : Fin (m + 1)}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The diagonal unramified character is invariant under exchanging two positions with equal
parameters. -/
theorem kpUnramifiedDiagonalCharacter_comp_swap (z : Fin (m + 1) → ℂˣ) (hz : z k = z k')
    (t : Fin (m + 1) → Fˣ) :
    kpUnramifiedDiagonalCharacter hϖ z (t ∘ Equiv.swap k k') = kpUnramifiedDiagonalCharacter hϖ z t := by
  simp only [kpUnramifiedDiagonalCharacter_apply, Function.comp_apply]
  rw [← Equiv.prod_comp (Equiv.swap k k') (fun i => z i ^ ord hϖ (t i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rcases eq_or_ne i k with rfl | hik
  · simp [hz]
  rcases eq_or_ne i k' with rfl | hik'
  · simp [hz]
  rw [Equiv.swap_apply_of_ne_of_ne hik hik']

variable (hk : k.val + 1 = k'.val)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- The multiplier is trivial on `w u(e)` for the transposition `w` of two positions with equal
parameters. -/
theorem kpUnramifiedIwasawaMultiplier_permutation_transvectionUnit (z : Fin (m + 1) → ℂˣ)
    (hz : z k = z k') (e : F) :
    kpUnramifiedIwasawaMultiplier hϖ z
      (permutation (m + 1) F (simpleReflection k k') * transvectionUnit k k' (ne_of_succ hk) e) =
      1 := by
  have hkk : k ≠ k' := ne_of_succ hk
  set W := permutation (m + 1) F (simpleReflection k k') with hW
  have hWK : W ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer m :=
    AffineGeneric.permutation_mem_integralSubgroup _
  by_cases he : e ∈ (ValuativeRel.valuation F).integer
  · exact kpUnramifiedIwasawaMultiplier_of_mem hϖ z
      (mul_mem hWK (transvectionUnit_mem_integralSubgroup hkk he))
  have he0 : e ≠ 0 := by
    rintro rfl
    exact he (zero_mem _)
  set c : Fˣ := Units.mk0 e he0 with hc
  have hce : (c : F) = e := rfl
  have hcinv : (c : F)⁻¹ ∈ (ValuativeRel.valuation F).integer := by
    rw [Valuation.mem_integer_iff, map_inv₀]
    rw [Valuation.mem_integer_iff, not_le] at he
    exact inv_le_one_of_one_le₀ he.le
  have hWi : W⁻¹ = W := permutation_simpleReflection_inv k k'
  have hB := transvectionUnit_bruhat_diagonalUnits hkk c
  rw [← hW, ← GeneralLinear.PositiveSpherical.transvectionUnit_inv, hce] at hB
  set d : Fin (m + 1) → Fˣ := fun i => if i = k then -c⁻¹ else if i = k' then c else 1 with hd
  have key : W⁻¹ * transvectionUnit k k' hkk e = transvectionUnit k k' hkk e⁻¹ * diagonalUnits d *
      (W⁻¹ * transvectionUnit k k' hkk e⁻¹ * W) := by
    rw [← hB]
    group
  have hK' : W⁻¹ * transvectionUnit k k' hkk e⁻¹ * W ∈
      Conductor.integralSubgroup (ValuativeRel.valuation F).integer m :=
    mul_mem (mul_mem (inv_mem hWK) (transvectionUnit_mem_integralSubgroup hkk (hce ▸ hcinv))) hWK
  have hord : ord hϖ (-c⁻¹) = -ord hϖ c := by
    have h : (-c⁻¹ : Fˣ) = (-1) * c ^ (-1 : ℤ) := by rw [zpow_neg_one, neg_one_mul]
    rw [h, Conductor.UnramifiedPrincipalSeries.ord_mul hϖ,
      Conductor.UnramifiedPrincipalSeries.ord_zpow hϖ,
      (Conductor.UnramifiedPrincipalSeries.ord_eq_zero_iff hϖ (-1)).mpr (by simp)]
    ring
  calc
    kpUnramifiedIwasawaMultiplier hϖ z (W * transvectionUnit k k' hkk e) =
        kpUnramifiedIwasawaMultiplier hϖ z (W⁻¹ * transvectionUnit k k' hkk e) := by rw [hWi]
    _ = kpUnramifiedIwasawaMultiplier hϖ z (transvectionUnit k k' hkk e⁻¹ * diagonalUnits d) := by
        rw [key, kpUnramifiedIwasawaMultiplier_mul_integral hϖ z _ hK']
    _ = kpUnramifiedDiagonalCharacter hϖ z d := by
        rw [kpUnramifiedIwasawaMultiplier_unipotent_mul hϖ z _
          (GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent (lt_of_succ hk) _),
          kpUnramifiedIwasawaMultiplier_diagonalUnits]
    _ = 1 := by
        rw [kpUnramifiedDiagonalCharacter_apply,
          Finset.prod_eq_mul k k' hkk (fun i _ hi => by simp [hd, hi.1, hi.2]) (by simp) (by simp)]
        simp only [hd, ↓reduceIte, hkk.symm, hord, ← hz, zpow_neg, inv_mul_cancel]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk in
/-- The multiplier is invariant under left multiplication by `w u(e)`, for the transposition `w` of
two adjacent positions with equal parameters. -/
theorem kpUnramifiedIwasawaMultiplier_permutation_transvectionUnit_mul (z : Fin (m + 1) → ℂˣ)
    (hz : z k = z k') (e : F) (X : GeneralLinear (m + 1) F) :
    kpUnramifiedIwasawaMultiplier hϖ z
        (permutation (m + 1) F (simpleReflection k k') * transvectionUnit k k' (ne_of_succ hk) e * X) =
      kpUnramifiedIwasawaMultiplier hϖ z X := by
  have hkk : k ≠ k' := ne_of_succ hk
  set W := permutation (m + 1) F (simpleReflection k k') with hW
  have hWi : W⁻¹ = W := permutation_simpleReflection_inv k k'
  obtain ⟨U, hU, K, hK, hX⟩ := GeneralLinear.Iwasawa.exists_eq_exponent hϖ X
  set t : Fin (m + 1) → Fˣ := fun i => ϖ ^ exponent hϖ X i with ht
  have hT : torus ϖ (exponent hϖ X) = diagonalUnits t := rfl
  set e' := U k k' + e with he'
  set N := transvectionUnit k k' hkk e * U * (transvectionUnit k k' hkk e')⁻¹ with hN
  have hNU : N ∈ upperUnipotent (m + 1) F :=
    mul_mem (mul_mem
      (GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent (lt_of_succ hk) _) hU)
      (inv_mem (GeneralLinear.PositiveSpherical.transvectionUnit_mem_upperUnipotent
        (lt_of_succ hk) _))
  have hN0 : N k k' = 0 := GeneralLinear.PositiveSpherical.transvection_conj_entry hk hU e
  have hWN : W⁻¹ * N * W ∈ upperUnipotent (m + 1) F :=
    GeneralLinear.PositiveSpherical.permutation_inv_conj_mem_upperUnipotent_of_entry hk hNU hN0
  have hD := diagonalUnits_inv_conj_transvectionUnit hk t e'
  have hP := permutation_inv_conj_diagonalUnits (simpleReflection k k') t
  rw [← hW] at hP
  have hfac : W * transvectionUnit k k' hkk e * X =
      (W⁻¹ * N * W) * (diagonalUnits (t ∘ simpleReflection k k') *
        (W⁻¹ * transvectionUnit k k' hkk ((t k : F)⁻¹ * (t k' : F) * e'))) * K := by
    rw [← hP, ← hD, hX, hT]
    nth_rw 1 [← hWi]
    simp only [hN]
    group
  have hX' : kpUnramifiedIwasawaMultiplier hϖ z X = kpUnramifiedDiagonalCharacter hϖ z t := by
    rw [hX, kpUnramifiedIwasawaMultiplier_mul_integral hϖ z _ hK,
      kpUnramifiedIwasawaMultiplier_unipotent_mul hϖ z _ hU, hT,
      kpUnramifiedIwasawaMultiplier_diagonalUnits]
  rw [hfac, kpUnramifiedIwasawaMultiplier_mul_integral hϖ z _ hK,
    kpUnramifiedIwasawaMultiplier_unipotent_mul hϖ z _ hWN,
    kpUnramifiedIwasawaMultiplier_diagonalUnits_mul, hWi,
    kpUnramifiedIwasawaMultiplier_permutation_transvectionUnit hϖ hk z hz, mul_one, hX']
  exact kpUnramifiedDiagonalCharacter_comp_swap hϖ z hz t

end Linear

/-! ### Unramified twists and simple reflections -/

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonalUnits_injective :
    Function.Injective (diagonalUnits : (Fin (m + 1) → Fˣ) → GeneralLinear (m + 1) F) := by
  intro t t' h
  funext i
  apply Units.ext
  have h' := congrArg (fun x : GeneralLinear (m + 1) F => x i i) h
  simpa [GeneralLinear.Iwasawa.diagonalUnits_val] using h'

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The unramified torus character is computed from any diagonal matrix under the element. -/
theorem kpUnramifiedTorusCharacter_eq (z : Fin (m + 1) → ℂˣ)
    (x : leviPreimage (singletons (m + 1)) σ) {t : Fin (m + 1) → Fˣ}
    (hx : projection σ (x : σ.Extension) = diagonalUnits t) :
    kpUnramifiedTorusCharacter hϖ σ z x = kpUnramifiedDiagonalCharacter hϖ z t := by
  have h : kpTorusCoordinates σ x = t :=
    diagonalUnits_injective ((diagonalUnits_kpTorusCoordinates σ x).trans hx)
  change kpUnramifiedDiagonalCharacter hϖ z (kpTorusCoordinates σ x) = _
  rw [h]

variable {k k' : Fin (m + 1)} {g : σ.Extension}
  (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hg in
/-- Conjugation by a lift of the transposition of two positions with equal parameters preserves
the unramified torus character. -/
theorem kpUnramifiedTorusCharacter_simpleReflection_of_eq (z : Fin (m + 1) → ℂˣ) (hz : z k = z k')
    (x : leviPreimage (singletons (m + 1)) σ) :
    kpUnramifiedTorusCharacter hϖ σ z (torusPermutationConj σ hg x) =
      kpUnramifiedTorusCharacter hϖ σ z x := by
  obtain ⟨t, ht⟩ := exists_projection_eq_diagonalUnits x
  have hc : projection σ ((torusPermutationConj σ hg x : leviPreimage (singletons (m + 1)) σ) :
      σ.Extension) = diagonalUnits (t ∘ simpleReflection k k') := by
    rw [torusPermutationConj_apply_coe, map_mul, map_mul, map_inv, hg, ht]
    exact permutation_inv_conj_diagonalUnits _ t
  rw [kpUnramifiedTorusCharacter_eq hϖ z _ hc, kpUnramifiedTorusCharacter_eq hϖ z x ht]
  exact kpUnramifiedDiagonalCharacter_comp_swap hϖ z hz t

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The unramified torus character is trivial on the central elements `z_y`. -/
theorem kpUnramifiedTorusCharacter_kpSimpleCenter (z : Fin (m + 1) → ℂˣ) (hz : z k = z k')
    (y : Fˣ) :
    kpUnramifiedTorusCharacter hϖ σ z
      (kpSimpleCenter hg H c hA hσ y : leviPreimage (singletons (m + 1)) σ) = 1 := by
  change kpUnramifiedTorusCharacter hϖ σ z
    (torusPermutationConj σ hg (kpTorusPowerSection σ H c n hA hσ
        (Pi.mulSingle k y : Fin (m + 1) → Fˣ)).val *
      ((kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle k y : Fin (m + 1) → Fˣ)).val)⁻¹) = 1
  rw [map_mul, map_inv, kpUnramifiedTorusCharacter_simpleReflection_of_eq hϖ hg z hz,
    mul_inv_cancel]

variable (hn : (n : F) ≠ 0) (hk : k.val + 1 = k'.val)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hk hg in
/-- The Iwasawa multiplier is unchanged by the integration variable of a simple reflection. -/
theorem kpUnramifiedMultiplier_simple (z : Fin (m + 1) → ℂˣ) (hz : z k = z k') (s : F)
    (x : σ.Extension) :
    kpUnramifiedMultiplier hϖ z (g⁻¹ * kpTransvectionLift σ hn hk s * x) =
      kpUnramifiedMultiplier hϖ z x := by
  simp only [kpUnramifiedMultiplier, map_mul, map_inv, hg, projection_kpTransvectionLift,
    permutation_simpleReflection_inv]
  exact kpUnramifiedIwasawaMultiplier_permutation_transvectionUnit_mul hϖ hk z hz s _

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The character of the unramified twist on the common inducing subgroup. -/
theorem unramifiedTwist_character_apply (z : Fin (m + 1) → ℂˣ) (x : P.subgroup) :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).character x =
      P.character x * kpUnramifiedTorusCharacter hϖ σ z x.val :=
  rfl

include hg in
/-- Unramified twisting with equal parameters at the two positions commutes with the Weyl
pullback by the transposition. -/
theorem weylTwist_unramifiedTwist (z : Fin (m + 1) → ℂˣ) (hz : z k = z k') :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist hg =
      KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ (P.weylTwist hg) z := by
  refine eq_of_subgroup_character _ _ rfl fun x => ?_
  change P.character _ * kpUnramifiedTorusCharacter hϖ σ z (torusPermutationConj σ hg x.val) =
    P.character _ * kpUnramifiedTorusCharacter hϖ σ z x.val
  rw [kpUnramifiedTorusCharacter_simpleReflection_of_eq hϖ hg z hz]
  rfl

/-- The multiplier of the regularization is unchanged by unramified twisting with equal parameters
at the two positions. -/
theorem simpleMultiplier_unramifiedTwist (z : Fin (m + 1) → ℂˣ) (hz : z k = z k') :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).simpleMultiplier
        hn hg H c hA hσ =
      P.simpleMultiplier hn hg H c hA hσ := by
  funext y
  simp only [simpleMultiplier]
  change _ * ((P.character (P.simpleCenterElement hg H c hA hσ y) *
    kpUnramifiedTorusCharacter hϖ σ z
      (kpSimpleCenter hg H c hA hσ y : leviPreimage (singletons (m + 1)) σ) : ℂˣ) : ℂ) = _
  rw [kpUnramifiedTorusCharacter_kpSimpleCenter hϖ hg H c hA hσ z hz, mul_one]
  rfl

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- Transport of the regularized scalar function along the unramified section equivalence: if
the scalar values of `f` are those of `f₀` multiplied by the Iwasawa multiplier, so are the
regularized scalar functions. -/
theorem regularizedSimpleScalar_of_unramified (z : Fin (m + 1) → ℂˣ) (hz : z k = z k')
    (P' : KPPrincipalSeriesCharacter σ D ε)
    (hP' : P' = KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z)
    (f : letI := D.topology; (P'.principalSeries hn).obj)
    (f₀ : letI := D.topology; (P.principalSeries hn).obj)
    (hf : ∀ x, P'.scalarValue hn f x = (kpUnramifiedMultiplier hϖ z x : ℂ) * P.scalarValue hn f₀ x)
    (x : σ.Extension) :
    P'.regularizedSimpleScalar hn hk hg H c hA hσ μ f x =
      (kpUnramifiedMultiplier hϖ z x : ℂ) * P.regularizedSimpleScalar hn hk hg H c hA hσ μ f₀ x := by
  subst hP'
  unfold regularizedSimpleScalar
  rw [simpleMultiplier_unramifiedTwist hϖ hg H c hA hσ hn P z hz]
  have he : (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).simpleIntegrand
      hn hk g f x = fun s => (kpUnramifiedMultiplier hϖ z x : ℂ) * P.simpleIntegrand hn hk g f₀ x s := by
    funext s
    simp only [simpleIntegrand]
    rw [hf, kpUnramifiedMultiplier_simple hϖ hg hn hk z hz]
  rw [he]
  exact kpRegularizedIntegral_const_mul (P.isKPRegularizable_simpleIntegrand hn hk hg H c hA hσ f₀ x) _

end KPPrincipalSeriesCharacter

end Cover

/-! ### Regular unramified twists -/

section Regular

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpUnramifiedDiagonalCharacter_mulSingle_pow (z : Fin (m + 1) → ℂˣ)
    (j : Fin (m + 1)) :
    kpUnramifiedDiagonalCharacter hϖ z ((Pi.mulSingle j ϖ : Fin (m + 1) → Fˣ) ^ n) = z j ^ n := by
  rw [kpUnramifiedDiagonalCharacter_apply, Fintype.prod_eq_single j]
  · rw [Pi.pow_apply, Pi.mulSingle_eq_same, ← zpow_natCast,
      Conductor.UnramifiedPrincipalSeries.ord_zpow,
      Conductor.UnramifiedPrincipalSeries.ord_uniformizer, mul_one, zpow_natCast]
  · intro i hi
    rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hi, one_pow,
      Conductor.UnramifiedPrincipalSeries.ord_one, zpow_zero]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The unramified torus character at the central element over `diag(ϖⁿ)` in position `j`. -/
theorem kpUnramifiedTorusCharacter_kpTorusPowerSection (z : Fin (m + 1) → ℂˣ) (j : Fin (m + 1)) :
    kpUnramifiedTorusCharacter hϖ σ z
      (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle j ϖ : Fin (m + 1) → Fˣ)).val = z j ^ n := by
  rw [kpUnramifiedTorusCharacter_eq hϖ z _ (by
    rw [kpTorusPowerSection_apply_coe, NormalizedTwoCocycle.Extension.projection_sectionMap])]
  exact kpUnramifiedDiagonalCharacter_mulSingle_pow hϖ z j

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The unramified torus character at the Weyl conjugate of the central element over `diag(ϖⁿ)`
in position `j`. -/
theorem kpUnramifiedTorusCharacter_torusPermutationConj_kpTorusPowerSection
    (z : Fin (m + 1) → ℂˣ) {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    (hg : projection σ g = permutation (m + 1) F w) (j : Fin (m + 1)) :
    kpUnramifiedTorusCharacter hϖ σ z (torusPermutationConj σ hg
      (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle j ϖ : Fin (m + 1) → Fˣ)).val) =
      z (w⁻¹ j) ^ n := by
  set t := (Pi.mulSingle j ϖ : Fin (m + 1) → Fˣ) ^ n with ht
  have hc : projection σ ((torusPermutationConj σ hg
      (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle j ϖ : Fin (m + 1) → Fˣ)).val :
        leviPreimage (singletons (m + 1)) σ) : σ.Extension) = diagonalUnits (t ∘ w) := by
    rw [torusPermutationConj_apply_coe, map_mul, map_mul, map_inv, hg, kpTorusPowerSection_apply_coe,
      NormalizedTwoCocycle.Extension.projection_sectionMap]
    exact permutation_inv_conj_diagonalUnits w t
  rw [kpUnramifiedTorusCharacter_eq hϖ z _ hc, kpUnramifiedDiagonalCharacter_apply]
  have h := kpUnramifiedDiagonalCharacter_mulSingle_pow (n := n) hϖ (z ∘ ⇑w⁻¹) j
  rw [kpUnramifiedDiagonalCharacter_apply] at h
  simp only [Function.comp_apply] at h
  rw [← h]
  refine Eq.trans ?_ (Equiv.prod_comp w (fun i => z (w⁻¹ i) ^ ord hϖ (t i)))
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.Perm.inv_def]

/-- A permutation that is neither the identity nor the transposition of `k` and `k'` moves some
position other than `k` and `k'`. -/
theorem exists_ne_of_ne_swap {m : ℕ} {k k' : Fin (m + 1)} (hkk : k ≠ k')
    {w : Equiv.Perm (Fin (m + 1))} (h1 : w ≠ 1) (hs : w ≠ Equiv.swap k k') :
    ∃ j, j ≠ k ∧ j ≠ k' ∧ w j ≠ j := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i, i = k ∨ i = k' → w i = k ∨ w i = k' := by
    intro i hi
    by_contra hne
    push Not at hne
    have hfix := hcon (w i) hne.1 hne.2
    have := w.injective hfix
    rcases hi with rfl | rfl
    · exact hne.1 this
    · exact hne.2 this
  rcases hmem k (Or.inl rfl) with hk | hk
  · have hk' : w k' = k' := by
      rcases hmem k' (Or.inr rfl) with h | h
      · exact absurd (w.injective (h.trans hk.symm)) hkk.symm
      · exact h
    apply h1
    ext i
    by_cases hik : i = k
    · subst hik; simp [hk]
    by_cases hik' : i = k'
    · subst hik'; simp [hk']
    simp [hcon i hik hik']
  · have hk' : w k' = k := by
      rcases hmem k' (Or.inr rfl) with h | h
      · exact h
      · exact absurd (w.injective (h.trans hk.symm)) hkk.symm
    apply hs
    ext i
    by_cases hik : i = k
    · subst hik; simp [hk]
    by_cases hik' : i = k'
    · subst hik'; simp [hk']
    simp [hcon i hik hik', Equiv.swap_apply_of_ne_of_ne hik hik']

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem two_zpow_injective {a b : ℤ} (h : (2 : ℂ) ^ a = (2 : ℂ) ^ b) : a = b := by
  have h' := congrArg norm h
  rw [norm_zpow, norm_zpow, Complex.norm_two] at h'
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h'

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The central character of an unramified twist. -/
theorem centralCharacter_unramifiedTwist_apply (z : Fin (m + 1) → ℂˣ)
    (x : Subgroup.center (leviPreimage (singletons (m + 1)) σ)) :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).centralCharacter x =
      P.centralCharacter x * kpUnramifiedTorusCharacter hϖ σ z x.val :=
  rfl

/-- If an unramified twist has a central character invariant under the Weyl twist by `w`, then at
the central element over `diag(ϖⁿ)` in position `w j` the parameters at `j` and `w j` compensate
the change of the original central character. -/
private theorem kpWeylTwist_mul_pow_eq (z : Fin (m + 1) → ℂˣ) {w : Equiv.Perm (Fin (m + 1))}
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F w) (j : Fin (m + 1))
    (h : kpWeylTwist σ hg
        (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).centralCharacter =
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).centralCharacter) :
    kpWeylTwist σ hg P.centralCharacter
        (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle (w j) ϖ : Fin (m + 1) → Fˣ)) * z j ^ n =
      P.centralCharacter
        (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle (w j) ϖ : Fin (m + 1) → Fˣ)) *
        z (w j) ^ n := by
  have hx := DFunLike.congr_fun h
    (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle (w j) ϖ : Fin (m + 1) → Fˣ))
  have h₁ := kpUnramifiedTorusCharacter_torusPermutationConj_kpTorusPowerSection hϖ H c hA hσ z hg
    (w j)
  have hw : w⁻¹ (w j) = j := by simp
  rw [hw] at h₁
  rw [← h₁, ← kpUnramifiedTorusCharacter_kpTorusPowerSection hϖ H c hA hσ z (w j)]
  exact hx

variable {k k' : Fin (m + 1)} {g : σ.Extension}

include H c hA hσ in
/-- If the Weyl twist by the transposition of two adjacent positions changes the central character,
some unramified twist with equal parameters at the two positions has a regular central
character. The parameters are `z_i = 2^{N e_i}` with `e_i = i` except `e_{k'} = k`; for every
other permutation only one `N` can fail, by evaluation at a central element over a power of the
uniformizer. -/
theorem exists_isKPRegular_unramifiedTwist
    (hg : projection σ g = permutation (m + 1) F (simpleReflection k k')) (hn : (n : F) ≠ 0)
    (hk : k.val + 1 = k'.val) (hP : kpWeylTwist σ hg P.centralCharacter ≠ P.centralCharacter) :
    ∃ z : Fin (m + 1) → ℂˣ, z k = z k' ∧ IsKPRegular σ
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).centralCharacter := by
  have hkk : k ≠ k' := ne_of_succ hk
  have hn0 : (n : ℤ) ≠ 0 := by
    intro h
    apply hn
    rw [Int.natCast_eq_zero.mp h, Nat.cast_zero]
  set u : ℂˣ := Units.mk0 2 two_ne_zero with hu
  set e : Fin (m + 1) → ℤ := fun i => if i = k' then (k : ℤ) else (i : ℤ) with he
  set z : ℕ → Fin (m + 1) → ℂˣ := fun N i => u ^ ((N : ℤ) * e i) with hz
  have hzk : ∀ N, z N k = z N k' := fun N => by simp [hz, he]
  set bad : Equiv.Perm (Fin (m + 1)) → Set ℕ := fun w => {N | ∃ (x : σ.Extension)
      (hx : projection σ x = permutation (m + 1) F w), kpWeylTwist σ hx
        (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P (z N)).centralCharacter =
        (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P (z N)).centralCharacter}
    with hbad
  have hsub : ∀ w, w ≠ 1 → (bad w).Subsingleton := by
    intro w hw1
    by_cases hws : w = simpleReflection k k'
    · intro N₁ hN₁
      exfalso
      obtain ⟨x, hx, hN⟩ := hN₁
      subst hws
      apply hP
      rw [kpWeylTwist_eq σ hg hx]
      refine MonoidHom.ext fun y => ?_
      have hy := DFunLike.congr_fun hN y
      rw [kpWeylTwist_apply, centralCharacter_unramifiedTwist_apply,
        centralCharacter_unramifiedTwist_apply] at hy
      have hinv := kpUnramifiedTorusCharacter_simpleReflection_of_eq hϖ hx (z N₁) (hzk N₁) y.val
      rw [show kpUnramifiedTorusCharacter hϖ σ (z N₁)
          ((Subgroup.centerCongr (torusPermutationConj σ hx) y).val) =
          kpUnramifiedTorusCharacter hϖ σ (z N₁) y.val from hinv] at hy
      exact mul_right_cancel hy
    · obtain ⟨j, hjk, hjk', hwj⟩ := exists_ne_of_ne_swap hkk hw1 hws
      have hd : e j - e (w j) ≠ 0 := by
        rw [sub_ne_zero]
        simp only [he, hjk', ↓reduceIte]
        split_ifs with h
        · exact fun h' => hjk (Fin.ext (by exact_mod_cast h'))
        · exact fun h' => hwj (Fin.ext (by exact_mod_cast h'.symm))
      intro N₁ hN₁ N₂ hN₂
      obtain ⟨x₁, hx₁, h₁⟩ := hN₁
      obtain ⟨x₂, hx₂, h₂⟩ := hN₂
      rw [kpWeylTwist_eq σ hx₂ hx₁] at h₂
      set a := kpWeylTwist σ hx₁ P.centralCharacter
        (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle (w j) ϖ : Fin (m + 1) → Fˣ)) with ha
      set b := P.centralCharacter
        (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle (w j) ϖ : Fin (m + 1) → Fˣ)) with hb
      have key : ∀ N : ℕ, a * z N j ^ n = b * z N (w j) ^ n →
          u ^ ((N : ℤ) * (e j - e (w j)) * n) = a⁻¹ * b := by
        intro N hN
        have hpow : ∀ i, z N i ^ n = u ^ ((N : ℤ) * e i * n) := fun i => by
          rw [zpow_mul, zpow_natCast]
        rw [hpow, hpow] at hN
        rw [mul_sub, sub_mul, zpow_sub]
        calc u ^ ((N : ℤ) * e j * n) * (u ^ ((N : ℤ) * e (w j) * n))⁻¹ =
            a⁻¹ * (a * u ^ ((N : ℤ) * e j * n)) * (u ^ ((N : ℤ) * e (w j) * n))⁻¹ := by group
          _ = a⁻¹ * (b * u ^ ((N : ℤ) * e (w j) * n)) * (u ^ ((N : ℤ) * e (w j) * n))⁻¹ := by
            rw [hN]
          _ = a⁻¹ * b := by group
      have e₁ := key N₁ (P.kpWeylTwist_mul_pow_eq hϖ H c hA hσ (z N₁) hx₁ j h₁)
      have e₂ := key N₂ (P.kpWeylTwist_mul_pow_eq hϖ H c hA hσ (z N₂) hx₁ j h₂)
      have h12 := congrArg (fun v : ℂˣ => (v : ℂ)) (e₁.trans e₂.symm)
      simp only [Units.val_zpow_eq_zpow_val, hu, Units.val_mk0] at h12
      have h12' := two_zpow_injective h12
      have h12'' := mul_right_cancel₀ hd (mul_right_cancel₀ hn0 h12')
      exact_mod_cast h12''
  have hfin : (⋃ w ∈ {w : Equiv.Perm (Fin (m + 1)) | w ≠ 1}, bad w).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun w hw => (hsub w hw).finite
  obtain ⟨N, hN⟩ := hfin.exists_notMem
  refine ⟨z N, hzk N, fun w x hx hw heq => hN ?_⟩
  exact Set.mem_biUnion hw ⟨x, hx, heq⟩

end KPPrincipalSeriesCharacter

end Regular

/-! ### The composite of the two regularized operators -/

section Composite

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

/-- Equal inducing data have an intertwiner preserving scalar values. -/
theorem exists_intertwiner_of_eq {P Q : KPPrincipalSeriesCharacter σ D ε} (h : P = Q) :
    ∃ I : KPPrincipalSeriesIntertwiner hn P Q,
      ∀ f x, Q.scalarValue hn (I f) x = P.scalarValue hn f x := by
  subst h
  exact ⟨Representation.IntertwiningMap.id _, fun _ _ => rfl⟩

/-- An intertwiner of a genuine principal series with itself is a scalar when the central
character is regular: by Kazhdan–Patterson, Proposition I.2.2, its intertwiners form a space of
dimension at most one. -/
theorem exists_eq_smul_of_isKPRegular (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : IsKPRegular σ P.centralCharacter) (E : KPPrincipalSeriesIntertwiner hn P P) :
    ∃ C : ℂ, ∀ f, E f = C • f := by
  let : TopologicalSpace σ.Extension := D.topology
  have hrank := (kpPrincipalSeriesHom F (m + 1) n σ D hn ε P.subgroup P.maximal P.character
    P.character P.continuous_character P.continuous_character P.coefficient P.coefficient hP).1
  change Module.rank ℂ ((P.principalSeries hn).obj ⟶ (P.principalSeries hn).obj) ≤ 1 at hrank
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hrank
  obtain ⟨a, ha⟩ := hv₀ (𝟙 _)
  obtain ⟨b, hb⟩ := hv₀ (SmoothRep.ofHom E)
  have happ : ∀ (r : ℂ) (φ : (P.principalSeries hn).obj ⟶ (P.principalSeries hn).obj) f,
      SmoothRep.hom (r • φ) f = r • SmoothRep.hom φ f := fun _ _ _ => rfl
  have h₁ : ∀ f, a • SmoothRep.hom v₀ f = f := fun f => by
    have h := congrArg (fun φ => SmoothRep.hom φ f) ha
    simp only [happ] at h
    exact h
  have h₂ : ∀ f, b • SmoothRep.hom v₀ f = E f := fun f => by
    have h := congrArg (fun φ => SmoothRep.hom φ f) hb
    simp only [happ] at h
    exact h
  by_cases ha0 : a = 0
  · refine ⟨0, fun f => ?_⟩
    have hf : f = 0 := by
      rw [← h₁ f, ha0, zero_smul]
    rw [hf, map_zero, smul_zero]
  · refine ⟨b / a, fun f => ?_⟩
    calc E f = b • SmoothRep.hom v₀ f := (h₂ f).symm
      _ = (b / a) • (a • SmoothRep.hom v₀ f) := by rw [smul_smul, div_mul_cancel₀ _ ha0]
      _ = (b / a) • f := by rw [h₁ f]

end KPPrincipalSeriesCharacter

variable {k k' : Fin (m + 1)} {g : σ.Extension}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inverse of a lift of a transposition lies over the same permutation matrix. -/
theorem projection_inv_of_simpleReflection
    (hg : projection σ g = permutation (m + 1) F (simpleReflection k k')) :
    projection σ g⁻¹ = permutation (m + 1) F (simpleReflection k k') := by
  rw [map_inv, hg, permutation_simpleReflection_inv]

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- Pulling back by a lift of a transposition and then by its inverse returns the original
datum. -/
theorem weylTwist_weylTwist_inv
    (hg : projection σ g = permutation (m + 1) F (simpleReflection k k')) :
    (P.weylTwist hg).weylTwist (projection_inv_of_simpleReflection hg) = P := by
  have h₁ : projection σ (g⁻¹ * g) =
      permutation (m + 1) F (simpleReflection k k' * simpleReflection k k') := by
    rw [map_mul, projection_inv_of_simpleReflection hg, hg, map_mul]
  rw [P.weylTwist_mul (projection_inv_of_simpleReflection hg) hg h₁]
  have he (x : σ.Extension) (v : Equiv.Perm (Fin (m + 1))) (hx : x = 1) (hv : v = 1)
      (h : projection σ x = permutation (m + 1) F v) : P.weylTwist h = P := by
    subst hx
    subst hv
    exact P.weylTwist_one h
  exact he _ _ (inv_mul_cancel g) (by rw [simpleReflection, Equiv.swap_mul_self]) h₁

variable (hk : k.val + 1 = k'.val)
  (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The composite scalar function `x ↦ L_s(L_t(S_f(g⁻¹ ũ(t) g ũ(s) x)))` of the two regularized
operators of a simple reflection: the outer regularization uses the multiplier of the Weyl
pullback and the inverse lift. -/
def compositeSimpleScalar (f : letI := D.topology; (P.principalSeries hn).obj)
    (x : σ.Extension) : ℂ :=
  kpRegularizedIntegral μ n
    ((P.weylTwist hg).simpleMultiplier hn (projection_inv_of_simpleReflection hg) H c hA hσ)
    (fun s => P.regularizedSimpleScalar hn hk hg H c hA hσ μ f
      (g * kpTransvectionLift σ hn hk s * x))

omit [BorelSpace F] [μ.IsAddHaarMeasure] in
/-- The second regularized operator applied to the image of the first one has the composite
scalar function. -/
theorem regularizedSimpleScalar_of_scalarValue_eq
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : ∀ f x, (P.weylTwist hg).scalarValue hn (I f) x =
      P.regularizedSimpleScalar hn hk hg H c hA hσ μ f x)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    (P.weylTwist hg).regularizedSimpleScalar hn hk (projection_inv_of_simpleReflection hg) H c hA hσ
        μ (I f) x =
      P.compositeSimpleScalar hn hk hg H c hA hσ μ f x := by
  unfold regularizedSimpleScalar compositeSimpleScalar
  congr 1
  funext s
  simp only [simpleIntegrand, inv_inv]
  exact hI f _

/-- When the Weyl twist by the transposition changes the central character, the composite scalar
function is a constant multiple of the scalar value function. The constant is found after an
unramified twist with regular central character, where the composite of the two operators is an
endomorphism and hence a scalar; the transport along the unramified section equivalence does not
change it. -/
theorem exists_compositeSimpleScalar_eq
    (hP : kpWeylTwist σ hg P.centralCharacter ≠ P.centralCharacter) :
    ∃ C : ℂ, ∀ f x, P.compositeSimpleScalar hn hk hg H c hA hσ μ f x = C * P.scalarValue hn f x := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  obtain ⟨z, hz, hreg⟩ := P.exists_isKPRegular_unramifiedTwist hϖ H c hA hσ hg hn hk hP
  set Pz := KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z with hPz
  obtain ⟨A₁, hA₁⟩ := Pz.exists_regularized_simple_intertwiner hn hk hg H c hA hσ μ
  obtain ⟨B₁, hB₁⟩ := (Pz.weylTwist hg).exists_regularized_simple_intertwiner hn hk
    (projection_inv_of_simpleReflection hg) H c hA hσ μ
  obtain ⟨T, hT⟩ := exists_intertwiner_of_eq hn (Pz.weylTwist_weylTwist_inv hg)
  obtain ⟨A₀, hA₀⟩ := P.exists_regularized_simple_intertwiner hn hk hg H c hA hσ μ
  obtain ⟨C, hC⟩ := exists_eq_smul_of_isKPRegular hn Pz hreg (T.comp (B₁.comp A₁))
  refine ⟨C, fun f x => ?_⟩
  set Φf := P.unramifiedSectionEquiv hϖ hn z f with hΦf
  have h₁ : ∀ y, Pz.scalarValue hn Φf y =
      (kpUnramifiedMultiplier hϖ z y : ℂ) * P.scalarValue hn f y :=
    P.unramifiedSectionEquiv_scalarValue hϖ hn z f
  have h₂ : ∀ y, (Pz.weylTwist hg).scalarValue hn (A₁ Φf) y =
      (kpUnramifiedMultiplier hϖ z y : ℂ) * (P.weylTwist hg).scalarValue hn (A₀ f) y := by
    intro y
    rw [hA₁, hA₀]
    exact P.regularizedSimpleScalar_of_unramified hϖ hg H c hA hσ hn hk μ z hz Pz rfl Φf f h₁ y
  have h₃ := (P.weylTwist hg).regularizedSimpleScalar_of_unramified hϖ
    (projection_inv_of_simpleReflection hg) H c hA hσ hn hk μ z hz (Pz.weylTwist hg)
    (P.weylTwist_unramifiedTwist hϖ hg z hz) (A₁ Φf) (A₀ f) h₂ x
  rw [regularizedSimpleScalar_of_scalarValue_eq hn P hk hg H c hA hσ μ A₀ hA₀ f x] at h₃
  have h₄ : Pz.scalarValue hn (T (B₁ (A₁ Φf))) x = C * Pz.scalarValue hn Φf x := by
    have h := hC Φf
    change T (B₁ (A₁ Φf)) = C • Φf at h
    rw [h, scalarValue_smul]
    rfl
  rw [hT, hB₁, h₃, h₁] at h₄
  have h₅ : (kpUnramifiedMultiplier hϖ z x : ℂ) * P.compositeSimpleScalar hn hk hg H c hA hσ μ f x =
      (kpUnramifiedMultiplier hϖ z x : ℂ) * (C * P.scalarValue hn f x) := by
    rw [h₄]
    ring
  exact mul_left_cancel₀ (Units.ne_zero _) h₅

end KPPrincipalSeriesCharacter

end Composite

end Langlands.KazhdanPatterson
