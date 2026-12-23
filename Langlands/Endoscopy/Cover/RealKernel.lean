import Langlands.Endoscopy.Cover.Torus
import Mathlib.RepresentationTheory.Coinvariants

/-! # The discrete real kernel and the pseudo-fundamental group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Representation

universe u

/-- The nonidentity element of a group of order two. -/
structure RealConjugation (Γ : Type u) [Group Γ] where
  σ : Γ
  ne : σ ≠ 1
  sq : σ * σ = 1
  cases : ∀ s, s = 1 ∨ s = σ

/-- Projection from the complex multiplicative group to its compact factor. -/
def circlePart : ℂˣ →* Circle where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr z.ne_zero)])⟩
  map_one' := by apply Circle.ext; change (↑(1 : ℂˣ) : ℂ) / _ = 1; simp
  map_mul' z w := by
    apply Circle.ext
    change (↑(z * w) : ℂ) / (‖(↑(z * w) : ℂ)‖ : ℂ) =
      (z : ℂ) / (‖(z : ℂ)‖ : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ))
    rw [Units.val_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  (c : RealConjugation Γ) (ρ : Representation ℤ Γ M)

/-- The group in (2.9.1), using the action on the algebraic fundamental group. -/
abbrev RealKernel := Multiplicative (Coinvariants ρ)

/-- Evaluation at the nontrivial pair, descended to the coinvariants. -/
def realValue : TwoCocycle ρ →* DualPoints (Coinvariants ρ) where
  toFun t := by
    let b := TwoCocycle.eval ρ t (c.σ, c.σ)
    let f := (MonoidHom.toAdditiveRight b).toIntLinearMap
    have hf : ∀ s, f ∘ₗ ρ s = f := by
      intro s
      rcases c.cases s with rfl | rfl
      · rw [map_one]; rfl
      apply LinearMap.ext
      intro m
      obtain ⟨_, hl, hr, he⟩ := ((TwoCocycle.rep ρ) t).property
      have h := he c.σ c.σ c.σ m
      rw [c.sq, hl, hr, inv_eq_of_mul_eq_one_right c.sq] at h
      simp only [MonoidHom.one_apply, mul_one] at h
      exact congrArg Additive.ofMul h.symm
    exact MonoidHom.toAdditiveRight.symm (Coinvariants.lift ρ f hf).toAddMonoidHom
  map_one' := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨m, hm⟩ := Coinvariants.mk_surjective ρ x.toAdd
    rw [← (show Multiplicative.ofAdd (Coinvariants.mk ρ m) = x from congrArg Multiplicative.ofAdd hm)]
    rfl
  map_mul' t v := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨m, hm⟩ := Coinvariants.mk_surjective ρ x.toAdd
    rw [← (show Multiplicative.ofAdd (Coinvariants.mk ρ m) = x from congrArg Multiplicative.ofAdd hm)]
    rfl

/-- The dual of taking the compact part of the character at `(σ, σ)`. -/
def realEmbedding : RealKernel ρ →* PontryaginDual (TwoCocycle ρ) where
  toFun x :=
    { toFun t := circlePart (realValue c ρ t x)
      map_one' := by simp
      map_mul' t v := by simp
      continuous_toFun := continuous_of_discreteTopology }
  map_one' := PontryaginDual.ext fun t => by change circlePart (realValue c ρ t 1) = 1; simp
  map_mul' x y := PontryaginDual.ext fun t => by
    change circlePart (realValue c ρ t (x * y)) = circlePart _ * circlePart _
    rw [map_mul, map_mul]

/-- Restriction of finite-order characters to the discrete real kernel. -/
def realRestriction (n : ℕ) (χ : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ) :
    RealKernel ρ →* rootsOfUnity n ℂ := χ.toMonoidHom.comp (realEmbedding c ρ)

/-- The kernel inclusion of Kaletha §2.9, its naturality, and Corollary 2.9.2.
The last identity gives the invariant element defining the real E-group. -/
def RealKernelStatement : Prop :=
  ∀ {Δ A : Type u} [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [AddCommGroup A]
    (d : RealConjugation Δ) (α : Representation ℤ Δ A),
    Function.Bijective (realValue d α) ∧
    Function.Injective (realEmbedding d α) ∧
    (∀ {B : Type u} [AddCommGroup B] (β : Representation ℤ Δ B) (f : A →ₗ[ℤ] B)
      (hf : ∀ s m, f (α s m) = β s (f m)) (m : A),
      PontryaginDual.map (cocyclePull α β f hf)
        (realEmbedding d α (.ofAdd (Coinvariants.mk α m))) =
          realEmbedding d β (.ofAdd (Coinvariants.mk β (f m)))) ∧
    ∀ (n : ℕ) [NeZero n], Function.Bijective (realRestriction d α n) ∧
      ∀ (χ : PontryaginDual (TwoCocycle α) →ₜ* rootsOfUnity n ℂ)
        (t : TwoCocycle α), Represents α χ t →
          ∀ x, (realRestriction d α n χ x : ℂˣ) = realValue d α t x

end Langlands.Endoscopy.Cover
