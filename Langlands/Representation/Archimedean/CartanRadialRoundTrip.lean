import Langlands.Representation.Archimedean.CartanRadialWeyl
import Langlands.Representation.RealReductive.CartanPrimaryRoundTrip
import Langlands.Analysis.SmoothSectionExponential

/-! # Translation off and back onto a wall for smooth Cartan numerators -/

set_option autoImplicit false
noncomputable section

open Langlands.Algebra.HarishChandra Langlands.RealReductive
open Langlands.Analysis.SmoothCartesianGerm Module Finset
open scoped Classical TensorProduct

namespace Langlands.Archimedean

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Set F} (hU : IsOpen U) {K : Type*} [Fintype K]

local notation "Fℂ" => ℂ ⊗[ℝ] F
local notation "S" => SymmetricAlgebra ℂ Fℂ
local notation "W" => rootReflectionGroup H

/-- On a Cartan numerator multiply by a finite sum of exponentials, then apply
an order `n` primary projector in the constant coefficient operators. -/
def cartanRadialTranslation (e : Fℂ ≃ₗ[ℂ] H) (μ : K → Dual ℂ H)
    (n : ℕ) (a : K → ℂ) (p : S) (m : smoothSections hU) : smoothSections hU :=
  cartanPrimaryTranslation μ (fun γ => sectionExponential hU (e.dualMap γ)) n a p m

local notation "N" => Fintype.card W

set_option maxHeartbeats 350000 in
/-- The round trip on a smooth solution of the invariant differential equations
at the wall parameter `Λ₀` multiplies by its Weyl stabilizer order. -/
theorem cartanRadialTranslation_roundTrip [Fintype W] (e : Fℂ ≃ₗ[ℂ] H)
    (Λ₀ Λ₁ : Dual ℂ H) (μ : K → Dual ℂ H)
    (hreg : Function.Injective fun w : W => w.val Λ₁)
    (h : IsUniqueWallShift W Λ₀ Λ₁ μ)
    (a b : K → ℂ) (hab : ∀ (w : W) i, w.val Λ₁ + μ i = w.val Λ₀ → a i * b i = 1)
    (p q : S)
    (hp : ∀ (α : Dual ℂ H), (∃ t : W, t.val α = Λ₀) →
      ∀ i, SymmetricAlgebra.lift (e.dualMap (α - μ i)) p =
        if ∃ s : W, s.val (α - μ i) = Λ₁ then 1 else 0)
    (hq : ∀ (α : Dual ℂ H), (∃ t : W, t.val α = Λ₀) →
      ∀ i j, SymmetricAlgebra.lift (e.dualMap (α - μ i + μ j)) q =
        if ∃ t : W, t.val (α - μ i + μ j) = Λ₀ then 1 else 0)
    (m : smoothSections hU) (heigen : IsInvariantCartanEigenvector
      (cartanSliceWeylAction e) (SymmetricAlgebra.lift (e.dualMap Λ₀)) m) :
    cartanRadialTranslation hU e μ N b q (cartanRadialTranslation hU e (-μ) N a p m) =
      ((univ.filter fun w : W => w.val Λ₀ = Λ₀).card : ℂ) • m := by
  unfold cartanRadialTranslation
  have h1 := cartanPrimaryTranslation_roundTrip (M := ↥(smoothSections hU))
    (A := S) (E := Dual ℂ H) W Λ₀ Λ₁ μ
    (fun β => SymmetricAlgebra.lift (e.dualMap β))
    (fun γ => sectionExponential hU (e.dualMap γ))
  have h2 := h1 hreg h a b hab p q
  have h3 := h2 hp hq
  refine h3 ?_ ?_
    (cartanSliceWeylAction e) ?_ m heigen
  · intro β γ v hv
    rw [map_add]
    exact pow_smul_sectionExponential_eq_zero hU _ _ v N hv
  · intro γ v
    rw [map_neg, sectionExponential_neg_cancel]
  · intro w
    apply AlgHom.ext
    intro r
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eval_cartanSliceWeylAction,
      LinearEquiv.symm_apply_apply]

end Langlands.Archimedean
