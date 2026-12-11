import Langlands.Algebra.HarishChandra.CartanVermaCenter
import Langlands.Algebra.HarishChandra.CartanVermaWord
import Langlands.Algebra.HahnAugmentation
import Langlands.Algebra.TwistedEnvelopingTrace
import Mathlib.Algebra.Algebra.Prod

/-!
# Specialization of the graded Verma trace

The Hahn evaluation and complex augmentation of the localized Cartan word
polynomial extend together from Cartan words to the enveloping algebra.
-/

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra.SortedWeightBasis

open Langlands.Algebra.UniversalEnveloping

noncomputable section

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
variable {H : LieSubalgebra ℂ L} {X : H} (B : SortedWeightBasis H X)

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The Cartan word polynomial evaluated at the negative-root eigenvalues
and their reciprocal differences from one. -/
def highestWeightVermaWordValue (ν : H →ₗ[ℂ] ℂ) (a : Fin B.n → ℂ) (w : List H) : ℂ :=
  MvPolynomial.aeval (Sum.elim (fun i : B.NegativeLetterIndex => a i)
    (fun i : B.NegativeLetterIndex => (1 - a i)⁻¹)) (B.highestWeightVermaWordPolynomial ν w)

/-- The Cartan word polynomial evaluated in the augmentation localization. -/
def localizedVermaWordValue (ν : H →ₗ[ℂ] ℂ) (a : Fin B.n → ℂ)
    (ha : ∀ i : B.NegativeLetterIndex, a i ≠ 1) (w : List H) : AugmentationLocalization :=
  MvPolynomial.aeval (Sum.elim
    (fun i : B.NegativeLetterIndex => localizedMonomial (-realWeight B.w X i) (a i))
    (fun i : B.NegativeLetterIndex => localizedGeometricSum (-realWeight B.w X i) (a i) (ha i)))
    (B.highestWeightVermaWordPolynomial ν w)

@[simp]
theorem localizedAugmentation_vermaWordValue (ν : H →ₗ[ℂ] ℂ) (a : Fin B.n → ℂ)
    (ha : ∀ i : B.NegativeLetterIndex, a i ≠ 1) (w : List H) :
    localizedAugmentation (B.localizedVermaWordValue ν a ha w) =
      B.highestWeightVermaWordValue ν a w := by
  rw [localizedVermaWordValue, MvPolynomial.comp_aeval_apply, highestWeightVermaWordValue]
  refine congrArg (fun f => MvPolynomial.aeval f (B.highestWeightVermaWordPolynomial ν w)) ?_
  funext i
  cases i <;> simp

@[simp]
theorem augmentationLocalizationToHahn_vermaWordValue (hab : IsLieAbelian H)
    (ν : H →ₗ[ℂ] ℂ) (a : Fin B.n → ℂ) (ha : ∀ i : B.NegativeLetterIndex, a i ≠ 1)
    (w : List H) :
    augmentationLocalizationToHahn (B.localizedVermaWordValue ν a ha w) =
      B.highestWeightVermaTrace hab ν a (w.map (fun h : H => ι (h : L))).prod := by
  rw [localizedVermaWordValue, MvPolynomial.comp_aeval_apply, B.highestWeightVermaTrace_cartanWord]
  refine congrArg (fun f => MvPolynomial.aeval f (B.highestWeightVermaWordPolynomial ν w)) ?_
  funext i
  obtain i | i := i
  · exact augmentationLocalizationToHahn_monomial _ _
  · exact augmentationLocalizationToHahn_geometricSum (neg_pos.mpr i.2) _ (ha i)

variable [FiniteDimensional ℂ L]

private theorem highestWeightVermaTrace_center (hC : IsSplitCartan H)
    (hX : IsRealRegular H X) (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ)
    (a : Fin B.n → ℂ) (z : Subalgebra.center ℂ U) :
    B.highestWeightVermaTrace hab ν a (z : U) =
      highestWeightVermaCentralCharacter hC hX ν z • B.highestWeightVermaTrace hab ν a 1 := by
  have h : highestWeightVermaAction H X ν (z : U) =
      highestWeightVermaCentralCharacter hC hX ν z • highestWeightVermaAction H X ν 1 := by
    apply LinearMap.ext
    intro v
    simpa only [map_one, LinearMap.smul_apply, Module.End.one_apply] using
      highestWeightVermaAction_center hC hX ν z v
  simp only [highestWeightVermaTrace, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, map_smul]

/-- A twisted trace with the regular Cartan word values of a Verma trace, up to
a common scalar, has the Verma central character on each central element. -/
theorem central_value_of_vermaWordValues (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (hab : IsLieAbelian H) (ν : H →ₗ[ℂ] ℂ) (a : Fin B.n → ℂ)
    (twist : U →ₐ[ℂ] U) (hH : ∀ h : H, twist (ι (h : L)) = ι (h : L))
    (hF : ∀ i, twist (ι (B.b i)) = a i • ι (B.b i))
    (ha : ∀ i, a i = 1 → realWeight B.w X i = 0)
    (κ : ℂ) (T : U →ₗ[ℂ] ℂ)
    (hT : ∀ i (z : U), T (ι (B.b i) * z) = a i * T (z * ι (B.b i)))
    (hw : ∀ w : List H, T (w.map (fun h : H => ι (h : L))).prod =
      κ * B.highestWeightVermaWordValue ν a w) (z : Subalgebra.center ℂ U) :
    T (z : U) = highestWeightVermaCentralCharacter hC hX ν z • T 1 := by
  let φ := augmentationLocalizationToHahn.prod localizedAugmentation
  let q := fun i : Fin B.n => localizedMonomial (-realWeight B.w X i) (a i)
  let S := (κ • B.highestWeightVermaTrace hab ν a).prod T
  have hq : ∀ i, q i = 1 ∨ IsUnit (1 - q i) := by
    intro i
    by_cases hi : a i = 1
    · left
      simp [q, ha i hi, hi]
    · right
      exact IsUnit.of_mul_eq_one _ (one_sub_localizedMonomial_mul_localizedGeometricSum _ _ hi)
  have hcycle (i : Fin B.n) (v : U) :
      S (ι (B.b i) * v) = φ (q i) * S (v * ι (B.b i)) := by
    apply Prod.ext
    · change κ • B.highestWeightVermaTrace hab ν a (ι (B.b i) * v) =
        augmentationLocalizationToHahn (q i) *
          (κ • B.highestWeightVermaTrace hab ν a (v * ι (B.b i)))
      rw [B.highestWeightVermaTrace_ι_mul hab ν a twist hH hF]
      simp only [q, augmentationLocalizationToHahn_monomial, ← HahnSeries.single_zero_mul_eq_smul]
      ac_rfl
    · change T (ι (B.b i) * v) = localizedAugmentation (q i) * T (v * ι (B.b i))
      rw [hT]
      simp [q]
  have hfixed (l : List (Fin B.n)) (hl : ∀ i ∈ l, q i = 1) :
      S (l.map (fun i => ι (B.b i))).prod ∈ φ.range := by
    have hmem (i : Fin B.n) (hi : i ∈ l) : B.b i ∈ H := by
      have h := congrArg localizedAugmentation (hl i hi)
      simp only [q, localizedAugmentation_monomial, map_one] at h
      exact (B.zero i (ha i h)).1
    let w : List H := l.attach.map fun i => ⟨B.b i.val, hmem i.val i.property⟩
    have he : w.map (fun h : H => ι (h : L)) = l.map (fun i => ι (B.b i)) := by
      calc
        _ = (l.attach.map Subtype.val).map (fun i => ι (B.b i)) := by
          simp only [w, List.map_map, Function.comp_def]
        _ = _ := by rw [List.attach_map_subtype_val]
    have hneg (i : B.NegativeLetterIndex) : a i ≠ 1 := fun hi =>
      (ne_of_lt i.2) (ha i hi)
    rw [← he]
    refine ⟨κ • B.localizedVermaWordValue ν a hneg w, ?_⟩
    change (augmentationLocalizationToHahn (κ • B.localizedVermaWordValue ν a hneg w),
      localizedAugmentation (κ • B.localizedVermaWordValue ν a hneg w)) =
      (κ • B.highestWeightVermaTrace hab ν a (w.map (fun h : H => ι (h : L))).prod,
        T (w.map (fun h : H => ι (h : L))).prod)
    simp only [map_smul, B.augmentationLocalizationToHahn_vermaWordValue hab,
      B.localizedAugmentation_vermaWordValue, hw, smul_eq_mul]
  have hr := twistedTrace_mem_range_of_fixed_words B.b φ q S hq hcycle hfixed
  obtain ⟨r, hrz⟩ := hr (z : U)
  obtain ⟨s, hrs⟩ := hr 1
  let c := highestWeightVermaCentralCharacter hC hX ν z
  change (augmentationLocalizationToHahn r, localizedAugmentation r) =
    (κ • B.highestWeightVermaTrace hab ν a (z : U), T (z : U)) at hrz
  change (augmentationLocalizationToHahn s, localizedAugmentation s) =
    (κ • B.highestWeightVermaTrace hab ν a 1, T 1) at hrs
  have he : r = c • s := by
    have hrz' : augmentationLocalizationToHahn r =
        κ • B.highestWeightVermaTrace hab ν a (z : U) := congrArg Prod.fst hrz
    have hrs' : augmentationLocalizationToHahn s =
        κ • B.highestWeightVermaTrace hab ν a 1 := congrArg Prod.fst hrs
    apply augmentationLocalizationToHahn_injective
    rw [map_smul, hrz', hrs',
      B.highestWeightVermaTrace_center hC hX hab ν a z, smul_comm κ c]
  have hrz' : localizedAugmentation r = T (z : U) := congrArg Prod.snd hrz
  have hrs' : localizedAugmentation s = T 1 := congrArg Prod.snd hrs
  rw [← hrz', he, map_smul, hrs']

end

end Langlands.Algebra.HarishChandra.SortedWeightBasis
