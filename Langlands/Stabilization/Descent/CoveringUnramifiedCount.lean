import Langlands.Endoscopy.LocalDuality.AbelianH1
import Langlands.Weil.Pullback

/-! # The unramified group count for covering measures in MW VII.4.2 -/

namespace Langlands.Stabilization.Descent

open Langlands.Weil Langlands.Endoscopy.StableOrbit

universe u v w

/-- Fixed points of the unramified Galois group, written as the profinite integers. -/
def unramifiedFixed (Ξ : Type u) [CommGroup Ξ] [MulDistribMulAction ProfiniteIntegers Ξ] :
    Subgroup Ξ where
  carrier := MulAction.fixedPoints ProfiniteIntegers Ξ
  one_mem' g := smul_one g
  mul_mem' {x y} hx hy g := by rw [smul_mul', hx g, hy g]
  inv_mem' {x} hx g := by rw [smul_inv', hx g]

/-- MW VII.4.2(ii), the fixed-point and continuous cohomology count and its consequence
(2) for the middle terms of the exact sequence of finite groups on p. 798. -/
def CoveringUnramifiedCountStatement : Prop :=
  ∀ (Ξ : Type u) [CommGroup Ξ] [Finite Ξ] [MulDistribMulAction ProfiniteIntegers Ξ],
    (∀ x : Ξ, IsLocallyConstant (fun g : ProfiniteIntegers => g • x)) →
    Finite (LocallyConstantH1 ProfiniteIntegers Ξ) ∧
    Nat.card (unramifiedFixed Ξ) = Nat.card (LocallyConstantH1 ProfiniteIntegers Ξ) ∧
    ∀ {Y : Type v} {Z : Type w} [Group Y] [Group Z] [Finite Y] [Finite Z]
      (i : unramifiedFixed Ξ →* Y) (q : Y →* Z)
      (δ : Z →* LocallyConstantH1 ProfiniteIntegers Ξ),
      Function.Injective i → i.range = q.ker → q.range = δ.ker → Function.Surjective δ →
      Nat.card Y = Nat.card Z

end Langlands.Stabilization.Descent
