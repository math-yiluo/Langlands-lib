import Langlands.Geometry.Building.Admissible.FiniteUnramifiedExtensionValuation
import Langlands.Geometry.Building.Admissible.ScalarExtension
import Langlands.Geometry.Building.KPCharacterValuationExtension
import Langlands.FieldTheory.HenselianAutomorphismValuation
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

/-! # Character orders under scalar extension -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.Plancherel.TorusNormKernel

namespace Langlands.Geometry.Building.IntegerValuation

section Order

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  (v : Valuation k (WithZero (Multiplicative ℤ)))
  (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))) {e : ℕ}

/-- A positive ramification power gives extension of valuation rings. -/
theorem hasExtension_of_pow
    (h : ∀ a : k, vℓ (algebraMap k ℓ a) = v a ^ e) : v.HasExtension vℓ := by
  have he : e ≠ 0 := by
    rintro rfl
    simpa using h 0
  refine ⟨Valuation.isEquiv_iff_val_le_one.mpr fun {x} => ?_⟩
  rw [Valuation.comap_apply, h, pow_le_one_iff_of_nonneg zero_le he]

/-- Extension of a unit scales its real order by the ramification power. -/
theorem order_algebraMap_of_pow
    (h : ∀ a : k, vℓ (algebraMap k ℓ a) = v a ^ e) (a : kˣ) :
    order vℓ (Units.map (algebraMap k ℓ).toMonoidHom a) = (e : ℝ) * order v a := by
  simp only [order, orderUnits_toAdd]
  change ((-(vℓ (algebraMap k ℓ (a : k))).log : ℤ) : ℝ) =
    (e : ℝ) * ((-(v (a : k)).log : ℤ) : ℝ)
  rw [h, WithZero.log_pow]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast, mul_neg]

variable [FiniteDimensional k ℓ] [IsGalois k ℓ]

/-- The order of the field norm is the degree times the upper order after
accounting for the ramification power. -/
theorem order_norm_of_invariant
    (h : ∀ a : k, vℓ (algebraMap k ℓ a) = v a ^ e)
    (hinv : ∀ (σ : ℓ ≃ₐ[k] ℓ) z, vℓ (σ z) = vℓ z) (a : ℓˣ) :
    (e : ℝ) * order v (Units.map (Algebra.norm k : ℓ →* k) a) =
      (Module.finrank k ℓ : ℝ) * order vℓ a := by
  classical
  rw [← order_algebraMap_of_pow v vℓ h]
  have hn : vℓ (algebraMap k ℓ (Algebra.norm k (a : ℓ))) = vℓ (a : ℓ) ^ Module.finrank k ℓ := by
    rw [Algebra.norm_eq_prod_automorphisms, map_prod]
    simp only [hinv, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank]
  simp only [order, orderUnits_toAdd]
  change ((-(vℓ (algebraMap k ℓ (Algebra.norm k (a : ℓ)))).log : ℤ) : ℝ) =
    (Module.finrank k ℓ : ℝ) * ((-(vℓ (a : ℓ)).log : ℤ) : ℝ)
  rw [hn, WithZero.log_pow]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast, mul_neg]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

/-- Norm characters give the order of every upper rational character on the
extension of a lower rational point. -/
theorem order_normCharacter_of_invariant
    (h : ∀ a : k, vℓ (algebraMap k ℓ a) = v a ^ e)
    (hinv : ∀ (σ : ℓ ≃ₐ[k] ℓ) z, vℓ (σ z) = vℓ z)
    (χ : rationalCharacters (baseChanged k ℓ G)) (g : rationalPoints G) :
    (e : ℝ) * order v (rationalCharacterEval (normCharacter χ) g) =
      (Module.finrank k ℓ : ℝ) *
        order vℓ (rationalCharacterEval χ (rationalExtend k ℓ G g)) := by
  apply Eq.trans _ (order_norm_of_invariant v vℓ h hinv _)
  congr 1
  apply congrArg (order v)
  apply Units.ext
  exact normCharacter_eval χ g

end Order
end Langlands.Geometry.Building.IntegerValuation

namespace Langlands.Geometry.Building.MaximalUnramified

/-- The normalized integer valuation on a finite extension of the maximal
unramified field is invariant under field automorphisms. -/
theorem valuation_invariant_of_pow
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
    [FiniteDimensional (inertiaFixedField F) ℓ]
    (v : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    {e : ℕ} (h : ∀ a : inertiaFixedField F, v (algebraMap (inertiaFixedField F) ℓ a) =
      valuation F a ^ e) (σ : ℓ ≃+* ℓ) (z : ℓ) : v (σ z) = v z := by
  obtain ⟨hh, hr⟩ := valuationSubring_henselian_and_residue_isAlgClosed_of_pow F ℓ v e h
  let := hh
  let := hr
  have heq := Langlands.FieldTheory.isEquiv_comap_ringEquiv v σ
  have hs : Function.Surjective (v.comap (σ : ℓ →+* ℓ)) := hv.comp σ.surjective
  exact DFunLike.congr_fun
    (Langlands.Global.AdelicFunctoriality.valuation_eq_of_isEquiv_of_surjective heq hs hv) z

end Langlands.Geometry.Building.MaximalUnramified
