import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompleteFlags
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagComparison

/-! # The full Levi character of a flag with distinct labels -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura SmoothModel SmoothModel.Component
open scoped _root_.InnerProductSpace

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (hl : Function.Injective lab) {π : HilbertRepresentation.{v,b} P.pair.leviSubgroup}
  (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary)

include hl hi hu

private theorem exists_flagCharacter : ∃ f : P.pair.leviSubgroup →ₜ* ℂ,
    ∀ m x, π.action m x = f m • x := by
  have : Nontrivial π.Space := hi.1
  obtain ⟨v,hv⟩ := exists_ne (0 : π.Space)
  choose f hf using P.scalar hl hi hu
  have act (m : P.pair.leviSubgroup) (x : π.Space) : π.action m x = f m • x := by
    rw [hf]; rfl
  have hc : Continuous f := by
    have hn : ⟪v,v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
    have he : f = fun m => ⟪v,π.action m v⟫_ℂ / ⟪v,v⟫_ℂ := by
      funext m
      rw [act, inner_smul_right, mul_div_cancel_right₀ _ hn]
    rw [he]
    exact (continuous_const.inner (π.continuous_action.comp
      (continuous_id.prodMk continuous_const))).div_const _
  have ho : f 1 = 1 := by
    apply smul_left_injective ℂ hv
    change f 1 • v = (1 : ℂ) • v
    rw [← act, map_one, one_smul]; rfl
  have hm (m n) : f (m * n) = f m * f n := by
    apply smul_left_injective ℂ hv
    change f (m * n) • v = (f m * f n) • v
    rw [← act, map_mul, mul_smul]
    change π.action m (π.action n v) = _
    rw [act, act]
  exact ⟨{ toFun := f, map_one' := ho, map_mul' := hm, continuous_toFun := hc }, act⟩

/-- The scalar action on the entire Levi, including the split part. -/
def flagCharacter : P.pair.leviSubgroup →ₜ* ℂ := (P.exists_flagCharacter hl hi hu).choose

theorem flagCharacter_action (m : P.pair.leviSubgroup) (x : π.Space) :
    π.action m x = P.flagCharacter hl hi hu m • x :=
  (P.exists_flagCharacter hl hi hu).choose_spec m x

theorem flagCharacter_eq {m : P.pair.leviSubgroup} {z : ℂ} (h : ∀ x, π.action m x = z • x) :
    P.flagCharacter hl hi hu m = z := by
  have : Nontrivial π.Space := hi.1
  obtain ⟨v,hv⟩ := exists_ne (0 : π.Space)
  exact smul_left_injective ℂ hv ((P.flagCharacter_action hl hi hu m v).symm.trans (h v))

theorem flagCharacter_onZero (m : P.pair.zeroLeviSubgroup) (x : π.Space) :
    (onZero π).action m x = P.flagCharacter hl hi hu ⟨m,m.property.1⟩ • x :=
  P.flagCharacter_action hl hi hu _ x

theorem norm_flagCharacter_onZero (m : P.pair.zeroLeviSubgroup) :
    ‖P.flagCharacter hl hi hu ⟨m,m.property.1⟩‖ = 1 := by
  have : Nontrivial π.Space := hi.1
  obtain ⟨v,hv⟩ := exists_ne (0 : π.Space)
  have he : ‖(onZero π).action m v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  rw [P.flagCharacter_onZero hl hi hu, norm_smul] at he
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (he.trans (one_mul ‖v‖).symm)

theorem equivalent_iff_flagCharacter (f : P.pair.leviSubgroup →ₜ* P.pair.leviSubgroup) :
    π.IsEquivalent (π.comap f.toMonoidHom f.continuous) ↔
      ∀ m, P.flagCharacter hl hi hu (f m) = P.flagCharacter hl hi hu m := by
  constructor
  · intro h m
    apply P.flagCharacter_eq hl hi hu
    intro x
    rw [equal_action_of_equivalent (P.levi_commute hl) hi hu f h, P.flagCharacter_action hl hi hu]
  · intro h
    refine ⟨ContinuousLinearEquiv.refl ℂ π.Space, fun m x => ?_⟩
    change π.action m x = π.action (f m) x
    rw [P.flagCharacter_action hl hi hu, P.flagCharacter_action hl hi hu, h]

variable {t : P.pair.ComplexDual} (ht : SplitAction π t)
include ht

theorem flagCharacter_split (X : P.pair.splitPart) :
    P.flagCharacter hl hi hu (P.pair.splitPartExp X) = Complex.exp (t X) :=
  P.flagCharacter_eq hl hi hu (ht X)

theorem flagCharacter_factor (m : P.pair.leviSubgroup) :
    P.flagCharacter hl hi hu m =
      P.flagCharacter hl hi hu ⟨_,(P.pair.zeroLeviPart m).property.1⟩ *
        Complex.exp (t (P.pair.splitCoord m)) := by
  let z : P.pair.leviSubgroup := ⟨_,(P.pair.zeroLeviPart m).property.1⟩
  have he : z * P.pair.splitPartExp (P.pair.splitCoord m) = m :=
    Subtype.ext (P.pair.zeroLeviPart_mul_splitPartExp m)
  rw [← P.flagCharacter_split hl hi hu ht, ← map_mul, he]

theorem norm_flagCharacter (him : ∀ X, (t X).re = 0) (m : P.pair.leviSubgroup) :
    ‖P.flagCharacter hl hi hu m‖ = 1 := by
  rw [P.flagCharacter_factor hl hi hu ht, norm_mul, P.norm_flagCharacter_onZero hl hi hu,
    Complex.norm_exp, him, Real.exp_zero, one_mul]

theorem flagCharacter_diagonal (hd : R.dagger = AlgebraInvolution.ofStar)
    (m : P.pair.leviSubgroup) (X : P.pair.splitPart)
    (hX : X.val = Matrix.diagonal (fun i => (Real.log ‖(R.toUnits m).val i i‖ : K))) :
    P.flagCharacter hl hi hu m =
      P.flagCharacter hl hi hu ⟨_,(P.pair.zeroLeviPart m).property.1⟩ * Complex.exp (t X) := by
  have he : P.pair.splitCoord m = X := Subtype.ext ((P.splitCoord_diagonal hl hd m).trans hX.symm)
  rw [P.flagCharacter_factor hl hi hu ht, he]

/-- A stabilizer test using only the split parameter and the restriction to the zero Levi. -/
theorem equivalent_iff_zero_and_split (f : P.pair.leviSubgroup →ₜ* P.pair.leviSubgroup)
    {s : P.pair.ComplexDual} (hs : SplitAction (π.comap f.toMonoidHom f.continuous) s) :
    π.IsEquivalent (π.comap f.toMonoidHom f.continuous) ↔ s = t ∧
      ∀ m : P.pair.zeroLeviSubgroup, P.flagCharacter hl hi hu (f ⟨m,m.property.1⟩) =
        P.flagCharacter hl hi hu ⟨m,m.property.1⟩ := by
  constructor
  · intro h
    refine ⟨SplitAction.unique (σ := π) ?_ ht hi.1, fun m =>
      (P.equivalent_iff_flagCharacter hl hi hu f).mp h _⟩
    intro X x
    rw [← equal_action_of_equivalent (P.levi_commute hl) hi hu f h]
    exact hs X x
  · rintro ⟨rfl,h⟩
    apply (P.equivalent_iff_flagCharacter hl hi hu f).mpr
    intro m
    apply P.flagCharacter_eq hl hi hu
    intro x
    change (π.comap f.toMonoidHom f.continuous).action m x = _
    rw [hs.action]
    change Complex.exp _ • π.action (f ⟨_,(P.pair.zeroLeviPart m).property.1⟩) x = _
    rw [P.flagCharacter_action hl hi hu, h, ← P.flagCharacter_onZero hl hi hu, ← ht.action,
      P.flagCharacter_action hl hi hu]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
