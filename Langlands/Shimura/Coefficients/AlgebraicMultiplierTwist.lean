import Langlands.Shimura.Coefficients.RegularHighestWeight
import Mathlib.RepresentationTheory.Irreducible

/-! # Multiplier twists of algebraic coefficient representations -/

noncomputable section

open scoped TensorProduct

universe u v w

namespace Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation

variable {R : Type u} {A : Type v} [Field R] [Ring A] [Algebra R A]
  {σ : AlgebraInvolution R A} {W : Type w} [AddCommGroup W] [Module R W]
  (ρ : σ.AlgebraicRepresentation W) (m : ℤ)

/-- Multiply an algebraic coefficient action by the indicated power of the
similitude multiplier on every test algebra. -/
def twistMultiplier : σ.AlgebraicRepresentation W where
  act S _ _ := by
    let c := (multiplierPower m : σ.AlgebraicRepresentation W).act S
    exact
      { toFun := fun g => c g * ρ.act S g
        map_one' := by rw [_root_.map_one, _root_.map_one, one_mul]
        map_mul' := fun g h => by
          have hc : Commute (c h) (ρ.act S g) := by
            apply LinearEquiv.ext
            intro x
            change ((Points.multiplier σ S h ^ m : Sˣ) : S) • (ρ.act S g x) =
              ρ.act S g (((Points.multiplier σ S h ^ m : Sˣ) : S) • x)
            exact (LinearEquiv.map_smul (ρ.act S g) _ _).symm
          rw [_root_.map_mul, _root_.map_mul]
          exact hc.mul_mul_mul_comm _ _ }
  naturality {S T} _ _ _ _ f g x := by
    let c : σ.AlgebraicRepresentation W := multiplierPower m
    change (c.act T (σ.pointsMap f g)) (ρ.act T (σ.pointsMap f g) (f.toLinearMap.rTensor W x)) =
      f.toLinearMap.rTensor W (c.act S g (ρ.act S g x))
    rw [ρ.naturality, c.naturality]

@[simp] theorem twistMultiplier_act (S : Type u) [CommRing S] [Algebra R S]
    (g : σ.Points S) (x : S ⊗[R] W) :
    (ρ.twistMultiplier m).act S g x =
      (Points.multiplier σ S g ^ m : Sˣ) • ρ.act S g x :=
  rfl

/-- On the multiplier-one group the twist agrees with the original action. -/
theorem twistMultiplier_act_of_multiplier_eq_one (S : Type u) [CommRing S] [Algebra R S]
    (g : σ.Points S) (hg : Points.multiplier σ S g = 1) (x : S ⊗[R] W) :
    (ρ.twistMultiplier m).act S g x = ρ.act S g x := by
  rw [twistMultiplier_act, hg, one_zpow, one_smul]

private abbrev pointRepresentation (η : σ.AlgebraicRepresentation W) (S : Type u)
    [CommRing S] [Algebra R S] : Representation S (σ.Points S) (S ⊗[R] W) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (η.act S)

/-- Twisting by a multiplier character preserves the lattice of invariant subspaces. -/
def twistMultiplier_subrepresentationEquiv (S : Type u) [CommRing S] [Algebra R S] :
    Subrepresentation (pointRepresentation ρ S) ≃o
      Subrepresentation (pointRepresentation (ρ.twistMultiplier m) S) where
  toFun U := ⟨U.toSubmodule, fun g v hv => by
    change (ρ.twistMultiplier m).act S g v ∈ U.toSubmodule
    rw [twistMultiplier_act]
    exact U.toSubmodule.smul_mem (↑(Points.multiplier σ S g ^ m) : S)
      (U.apply_mem_toSubmodule g hv)⟩
  invFun U := ⟨U.toSubmodule, fun g v hv => by
    let c : Sˣ := Points.multiplier σ S g ^ m
    have h := U.apply_mem_toSubmodule g hv
    change (ρ.twistMultiplier m).act S g v ∈ U.toSubmodule at h
    rw [twistMultiplier_act] at h
    have h' := U.toSubmodule.smul_mem (↑c⁻¹ : S) h
    change c⁻¹ • c • ρ.act S g v ∈ U.toSubmodule at h'
    rwa [inv_smul_smul] at h'⟩
  left_inv U := Subrepresentation.ext rfl
  right_inv U := Subrepresentation.ext rfl
  map_rel_iff' := Iff.rfl

theorem isIrreducible_twistMultiplier (S : Type u) [Field S] [Algebra R S]
    (hρ : Representation.IsIrreducible (pointRepresentation ρ S)) :
    Representation.IsIrreducible (pointRepresentation (ρ.twistMultiplier m) S) :=
  (ρ.twistMultiplier_subrepresentationEquiv m S).isSimpleOrder_iff.mp hρ

/-- The multiplier twist changes the multiplier weight and preserves the
ordinary weights and highest-weight line in the same split chart. -/
theorem isRegularHighestWeight_twistMultiplier {n : ℕ} (hρ : IsRegularHighestWeight n ρ) :
    IsRegularHighestWeight n (ρ.twistMultiplier m) := by
  obtain ⟨K, _, _, _, I, _, C, h, μ, a, hc, hh, hwt, huni, hreg⟩ := hρ
  refine ⟨K, ‹_›, ‹_›, ‹_›, I, ‹_›, C, h, μ, m + a, hc, hh, ?_, ?_, hreg⟩
  · intro g t hg
    rw [twistMultiplier_act, hwt g t hg, smul_smul, ← mul_assoc, ← zpow_add]
  · intro g hg hg'
    rw [twistMultiplier_act_of_multiplier_eq_one ρ m K g hg]
    exact huni g hg hg'

end Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation
