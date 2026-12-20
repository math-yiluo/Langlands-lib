import Langlands.Endoscopy.Real.ProductFiniteModel
import Langlands.Weil.Representation.Induction
import Langlands.Representation.Twist.Definitions

/-! # Diagonalizing a finite-index induction with enough character extensions -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Global

universe u
variable {G : Type u} [Group G] {n : ℕ}

namespace CharacterInduction

variable (S : Subgroup G) (θ : S →* ℂˣ) (ξ : Fin n → G →* ℂˣ)
  (h : ∀ i, ∀ s : S, ξ i s = θ s)

/-- The function whose values are linear combinations of the extensions of `θ`. -/
def expansion (h : ∀ i, ∀ s : S, ξ i s = θ s) :
    (Fin n → ℂ) →ₗ[ℂ] Representation.coindV S.subtype (characterRepresentation θ) where
  toFun x := ⟨fun g => ∑ i, x i * (ξ i g : ℂ), by
    intro s g
    change ∑ i, x i * (ξ i (s.val * g) : ℂ) = (θ s : ℂ) * ∑ i, x i * (ξ i g : ℂ)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, h, Units.val_mul, mul_left_comm]⟩
  map_add' x y := by
    apply Subtype.ext
    funext g
    change ∑ i, (x i + y i) * (ξ i g : ℂ) = _
    simp only [add_mul, Finset.sum_add_distrib]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    funext g
    change ∑ i, (a * x i) * (ξ i g : ℂ) = a * ∑ i, x i * (ξ i g : ℂ)
    simp only [mul_assoc, Finset.mul_sum]

theorem expansion_injective (hi : Function.Injective ξ) :
    Function.Injective (expansion S θ ξ h) := by
  let f (i : Fin n) := (Units.coeHom ℂ).comp (ξ i)
  have hf : Function.Injective f := by
    intro i j he
    exact hi (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun he g))
  have hl := (linearIndependent_monoidHom G ℂ).comp f hf
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : ∑ i, x i • (fun g => (ξ i g : ℂ)) = (0 : G → ℂ) := by
    funext g
    rw [Finset.sum_apply]
    exact congrFun (congrArg Subtype.val hx) g
  exact funext (Fintype.linearIndependent_iff.mp hl x he)

variable [S.FiniteIndex]

/-- A basis of the induced line indexed by distinct extensions. -/
def equivalence (hi : Function.Injective ξ) (hn : S.index = n)
    (h : ∀ i, ∀ s : S, ξ i s = θ s) :
    (Fin n → ℂ) ≃ₗ[ℂ] FiniteRepresentation.induce S
      (FiniteRepresentation.of (characterRepresentation θ)) := by
  refine LinearEquiv.ofInjectiveOfFinrankEq (expansion S θ ξ h)
    (expansion_injective S θ ξ h hi) ?_
  change Module.finrank ℂ (Fin n → ℂ) =
    (FiniteRepresentation.induce S (FiniteRepresentation.of (characterRepresentation θ))).rank
  rw [Module.finrank_pi, Fintype.card_fin, FiniteRepresentation.rank_induce, hn,
    show (FiniteRepresentation.of (characterRepresentation θ)).rank = 1 from
      CommSemiring.finrank_self ℂ, mul_one]

theorem intertwines (hi : Function.Injective ξ) (hn : S.index = n) (g : G) (x : Fin n → ℂ) :
    equivalence S θ ξ hi hn h ((Matrix.diagonal fun i => (ξ i g : ℂ)) *ᵥ x) =
      (FiniteRepresentation.induce S (FiniteRepresentation.of (characterRepresentation θ))).representation
        g (equivalence S θ ξ hi hn h x) := by
  apply Subtype.ext
  funext t
  change ∑ i, ((Matrix.diagonal fun j => (ξ j g : ℂ)) *ᵥ x) i * (ξ i t : ℂ) =
    ∑ i, x i * (ξ i (t * g) : ℂ)
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal, map_mul, Units.val_mul]
  ring

end CharacterInduction

variable {K : Type u} [Field K] [NumberField K] {v : FinitePlace K}

/-- On the Weil factor the diagonal parameter is the actual induction
of the common restriction, provided there are as many distinct characters
as cosets. The comparison holds for every Deligne argument. -/
theorem diagonalRep_induction (e : RecAt v) (χ : Fin n → Quasi v)
    (S : Subgroup (WeilAt v)) [S.FiniteIndex] (θ : S →* ℂˣ)
    (hi : Function.Injective χ) (hn : S.index = n)
    (h : ∀ i, ∀ s : S, χ i (artin v e s) = θ s) :
    ∃ T : (Fin n → ℂ) ≃ₗ[ℂ] FiniteRepresentation.induce S
        (FiniteRepresentation.of (characterRepresentation θ)),
      ∀ (w : WeilAt v) (d : SL₂) (x : Fin n → ℂ),
        T (((diagonalRep e χ).val (w, d)).val *ᵥ x) =
          (FiniteRepresentation.induce S
            (FiniteRepresentation.of (characterRepresentation θ))).representation w (T x) := by
  let ξ (i : Fin n) := ((χ i).comp (artinHom v e)).toMonoidHom
  have hj : Function.Injective ξ := by
    intro i j he
    apply hi
    apply ContinuousMonoidHom.ext
    intro a
    obtain ⟨w, rfl⟩ := artin_surjective v e a
    exact DFunLike.congr_fun he w
  exact ⟨CharacterInduction.equivalence S θ ξ hj hn h,
    fun w _ x => CharacterInduction.intertwines S θ ξ h hj hn w x⟩

end Langlands.Endoscopy.Real.ProductGlobalization
