import Langlands.Group.GL.ComplexSphericalRankOneValue
import Langlands.Group.GL.PermutationInversionComposition

/-! # The complex spherical Gindikin–Karpelevich product -/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace Langlands.GeneralLinear.ComplexSpherical

open Iwasawa
open PositiveSpherical (inversionModulus permuteExponent residueUnit
  exists_descent permutationInversionCount_descent
  simpleReflection_mul_self isInversionRoot_simpleReflection_iff lt_of_succ)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

@[simp]
theorem weylAction_one (χ : ExponentCharacter m) : weylAction F 1 χ = χ := by
  apply MonoidHom.ext
  intro lam
  have h : inversionModulus F (1 : Equiv.Perm (Fin (m + 1))) lam = 1 :=
    Fintype.prod_empty _
  simp only [weylAction, MonoidHom.mul_apply, MonoidHom.comp_apply, h, map_one, mul_one]
  rfl

/-- The complex Weyl translates compose along a length-additive product. -/
theorem weylAction_mul {w₁ w₂ : Equiv.Perm (Fin (m + 1))}
    (h : permutationInversionCount (m + 1) (w₁ * w₂) =
      permutationInversionCount (m + 1) w₁ + permutationInversionCount (m + 1) w₂)
    (χ : ExponentCharacter m) :
    weylAction F (w₁ * w₂) χ = weylAction F w₁ (weylAction F w₂ χ) := by
  apply MonoidHom.ext
  intro lam
  have hmodulus : inversionModulus F (w₁ * w₂) lam =
      inversionModulus F w₂ (permuteExponent w₁ lam) * inversionModulus F w₁ lam := by
    simpa only [PositiveSpherical.weylAction_apply, MonoidHom.one_apply, one_mul] using
      DFunLike.congr_fun
        (PositiveSpherical.weylAction_mul (F := F) h (1 : PositiveSpherical.ExponentCharacter m)) lam
  simp only [weylAction, MonoidHom.mul_apply, MonoidHom.comp_apply, hmodulus, map_mul, mul_assoc]
  rfl

/-- The normalized complex root values are permuted by a simple reflection. -/
theorem rootValue_weylAction_simpleReflection {k k' : Fin (m + 1)}
    (hk : k.val + 1 = k'.val) (χ : ExponentCharacter m) (i j : Fin (m + 1)) :
    rootValue F (weylAction F (simpleReflection k k') χ) i j =
      rootValue F χ (simpleReflection k k' i) (simpleReflection k k' j) := by
  let s := simpleReflection k k'
  let lam := Multiplicative.ofAdd (Pi.single i 1 - Pi.single j 1 : Fin (m + 1) → ℤ)
  have hperm : permuteExponent s lam =
      Multiplicative.ofAdd (Pi.single (s i) 1 - Pi.single (s j) 1 : Fin (m + 1) → ℤ) := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    funext t
    change (Pi.single i 1 - Pi.single j 1 : Fin (m + 1) → ℤ) (s t) =
      (Pi.single (s i) 1 - Pi.single (s j) 1 : Fin (m + 1) → ℤ) t
    simp only [Pi.sub_apply, Pi.single_apply]
    have hswap (a : Fin (m + 1)) : s t = a ↔ t = s a := by
      change simpleReflection k k' t = a ↔ t = simpleReflection k k' a
      rw [simpleReflection, Equiv.swap_apply_eq_iff]
    simp only [hswap]
  have hmodulus : inversionModulus F s lam * residueUnit F ^ ((j.val : ℤ) - (i.val : ℤ)) =
      residueUnit F ^ (((s j).val : ℤ) - ((s i).val : ℤ)) := by
    simpa only [PositiveSpherical.rootValue, PositiveSpherical.weylAction_apply,
      MonoidHom.one_apply, one_mul] using
      PositiveSpherical.rootValue_weylAction_simpleReflection (F := F) hk
        (1 : PositiveSpherical.ExponentCharacter m) i j
  change (weylAction F s χ) lam *
      positiveUnitsToComplex (residueUnit F ^ ((j.val : ℤ) - (i.val : ℤ))) = _
  simp only [weylAction, MonoidHom.mul_apply, MonoidHom.comp_apply]
  rw [mul_assoc, ← map_mul, hmodulus, hperm]
  rfl

variable [MeasurableSpace F] [BorelSpace F]

/-- The spherical scalar of a Weyl permutation, with one Haar volume factor per inversion. -/
def sphericalIntertwiningScalar (μF : Measure F) (w : Equiv.Perm (Fin (m + 1)))
    (χ : ExponentCharacter m) : ℂ :=
  ∏ p ∈ permutationInversions (m + 1) w,
    (μF.real ((ValuativeRel.valuation F).integer : Set F) : ℂ) *
      gindikinKarpelevichFactor F (rootValue F χ p.1 p.2 : ℂ)

omit [BorelSpace F] in
@[simp]
theorem sphericalIntertwiningScalar_one (μF : Measure F) (χ : ExponentCharacter m) :
    sphericalIntertwiningScalar μF 1 χ = 1 := by
  have h : permutationInversions (m + 1) (1 : Equiv.Perm (Fin (m + 1))) = ∅ := by
    rw [← Finset.card_eq_zero, ← permutationInversionCount_eq_card_permutationInversions,
      permutationInversionCount_one]
  rw [sphericalIntertwiningScalar, h, Finset.prod_empty]

variable {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

/-- In the region of absolute convergence the spherical intertwining integral is the
Gindikin–Karpelevich product times the Weyl-translated spherical function. -/
theorem intertwining_spherical_product (μF : Measure F) [μF.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin (m + 1))) {χ : ExponentCharacter m}
    (hχ : PositiveSpherical.RootCondition F w (normCharacter χ)) (g : GeneralLinear (m + 1) F) :
    intertwining μF w (spherical hπ χ) g =
      sphericalIntertwiningScalar μF w χ * spherical hπ (weylAction F w χ) g := by
  suffices h : ∀ n, ∀ w : Equiv.Perm (Fin (m + 1)), permutationInversionCount (m + 1) w = n →
      ∀ χ, PositiveSpherical.RootCondition F w (normCharacter χ) →
        ∀ g, intertwining μF w (spherical hπ χ) g =
          sphericalIntertwiningScalar μF w χ * spherical hπ (weylAction F w χ) g from
    h _ w rfl χ hχ g
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn χ hχ g
    by_cases hw : w = 1
    · subst w
      rw [intertwining_one, sphericalIntertwiningScalar_one, weylAction_one, one_mul]
    obtain ⟨k, k', hk, hdesc⟩ := exists_descent hw
    let s := simpleReflection k k'
    have hsinv : s.symm = s := Equiv.swap_inv k k'
    have hw' : w * s * s = w := by
      change w * simpleReflection k k' * simpleReflection k k' = w
      rw [mul_assoc, simpleReflection_mul_self, mul_one]
    have hlen := permutationInversionCount_descent hk hdesc
    have hlt : permutationInversionCount (m + 1) (w * s) < n := by
      have h := permutationInversionCount_mul_simpleReflection hk hdesc
      change permutationInversionCount (m + 1) (w * s) + 1 =
        permutationInversionCount (m + 1) w at h
      omega
    have hsI : permutationInversions (m + 1) s = {(k, k')} := by
      ext ⟨i, j⟩
      rw [mem_permutationInversions_iff, Finset.mem_singleton, Prod.mk.injEq]
      simpa only [s, IsInversionRoot, simpleReflection, Equiv.swap_inv] using
        (isInversionRoot_simpleReflection_iff (i := i) (j := j) hk)
    have hI := (permutationInversions_mul_of_length_additive (w * s) s hlen).1
    rw [hw'] at hI
    have hχ' : PositiveSpherical.RootCondition F (w * s) (normCharacter (weylAction F s χ)) := by
      intro i j hij hwij
      have hp := (mem_permutationInversions_iff (m + 1) (w * s) (i, j)).mpr ⟨hij, hwij⟩
      have hp' : permutationOnPairs s.symm (i, j) ∈ permutationInversions (m + 1) w := by
        rw [hI]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨(i, j), hp, rfl⟩))
      rw [hsinv, mem_permutationInversions_iff] at hp'
      rw [normCharacter_weylAction, PositiveSpherical.rootValue_weylAction_simpleReflection hk]
      exact hχ (s i) (s j) hp'.1 hp'.2
    have hχs : ‖(rootValue F χ k k' : ℂ)‖ < 1 := by
      rw [norm_rootValue]
      exact NNReal.coe_lt_coe.mpr (Units.val_lt_val.mpr (hχ k k' (lt_of_succ hk) hdesc))
    have hs : intertwining μF s (spherical hπ χ) = fun g =>
        intertwining μF s (spherical hπ χ) 1 * spherical hπ (weylAction F s χ) g :=
      funext (intertwining_simpleReflection_spherical hπ hk μF χ)
    let a : ℂ := (μF.real ((ValuativeRel.valuation F).integer : Set F) : ℂ) *
      gindikinKarpelevichFactor F (rootValue F χ k k' : ℂ)
    have hsc : sphericalIntertwiningScalar μF w χ =
        a * sphericalIntertwiningScalar μF (w * s) (weylAction F s χ) := by
      unfold sphericalIntertwiningScalar
      conv_lhs => rw [← hw', prod_permutationInversions_mul_of_length_additive (w * s) s hlen,
        hsI, Finset.prod_singleton, hsinv]
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [rootValue_weylAction_simpleReflection hk]
      rfl
    have hInt := integrable_intertwining_spherical hπ μF w hχ g
    rw [← hw'] at hInt
    conv_lhs => rw [← hw', intertwining_mul μF hlen g hInt, hs,
      intertwining_const_mul, intertwining_simpleReflection_at_one hπ hk μF hχs]
    rw [ih _ hlt _ rfl _ hχ' g, ← weylAction_mul hlen, hw', hsc]
    simp only [a, mul_assoc]

end Langlands.GeneralLinear.ComplexSpherical
