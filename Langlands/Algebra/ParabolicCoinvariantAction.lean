import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Algebra.ParabolicCenterProjectionFiniteStatement
import Langlands.Algebra.RankOneMatrixPositiveCoinvariants

/-! # The descended Lie action and parabolic centre on coinvariants -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.UniversalEnveloping

open UniversalEnvelopingAlgebra
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open Langlands.Algebra.ParabolicCenterProjection (positiveRightIdeal)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g l V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- Descend a Lie action to the quotient by an invariant subspace. -/
def quotientLieAction (π : l →ₗ⁅ℂ⁆ Module.End ℂ V) (P : Submodule ℂ V)
    (hP : ∀ X : l, P ≤ P.comap (π X)) :
    l →ₗ⁅ℂ⁆ Module.End ℂ (V ⧸ P) :=
  { (P.mapQLinear P).comp (π.toLinearMap.codRestrict (Submodule.compatibleMaps P P) hP) with
    map_lie' := by
      intro X Y
      apply LinearMap.ext
      intro q
      obtain ⟨v, rfl⟩ := P.mkQ_surjective q
      change P.mkQ (π ⁅X, Y⁆ v) = P.mkQ (π X (π Y v)) - P.mkQ (π Y (π X v))
      rw [π.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, map_sub] }

theorem quotientLieAction_lift_apply (π : l →ₗ⁅ℂ⁆ Module.End ℂ V) (P : Submodule ℂ V)
    (hP : ∀ X : l, P ≤ P.comap (π X)) (u : U l) (v : V) :
    lift ℂ (quotientLieAction π P hP) u (P.mkQ v) = P.mkQ (lift ℂ π u v) := by
  induction u using envInduction generalizing v with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (P.mkQ.map_smul c v).symm
  | ι X => rw [lift_ι_apply, lift_ι_apply]; rfl
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hy, LinearMap.add_apply, map_add]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hy, hx]

variable (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) (N : LieSubalgebra ℂ g) (j : l →ₗ⁅ℂ⁆ g)

private theorem coinvariantSubspace_stable
    (hn : ∀ (X : l) (Y : N), ⁅j X, (Y : g)⁆ ∈ N) (X : l) :
    lieActionSpan (π.comp N.incl) ≤ (lieActionSpan (π.comp N.incl)).comap (π (j X)) := by
  apply iSup_le
  rintro Y _ ⟨v, rfl⟩
  let P := lieActionSpan (π.comp N.incl)
  let Y' : N := ⟨⁅j X, (Y : g)⁆, hn X Y⟩
  have hY : π (Y : g) (π (j X) v) ∈ P :=
    Submodule.mem_iSup_of_mem Y ⟨π (j X) v, rfl⟩
  have hY' : π (Y' : g) v ∈ P :=
    Submodule.mem_iSup_of_mem Y' ⟨v, rfl⟩
  change π (j X) (π (Y : g) v) ∈ P
  have he : π (j X) (π (Y : g) v) = π (Y : g) (π (j X) v) + π (Y' : g) v := by
    dsimp [Y']
    rw [π.map_lie, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply]
    abel
  rw [he]
  exact P.add_mem hY hY'

/-- A Lie algebra normalizing `N` acts on the quotient by the images of the `N`-action. -/
def normalizerCoinvariantLie (hn : ∀ (X : l) (Y : N), ⁅j X, (Y : g)⁆ ∈ N) :
    l →ₗ⁅ℂ⁆ Module.End ℂ (V ⧸ lieActionSpan (π.comp N.incl)) :=
  quotientLieAction (π.comp j) (lieActionSpan (π.comp N.incl))
    (coinvariantSubspace_stable π N j hn)

private theorem positiveRightIdeal_kills_coinvariants (H : g)
    (hN : ∀ (n : ℕ) (X : g), ⁅H, X⁆ = ((n + 1 : ℕ) : ℂ) • X → X ∈ N)
    (u : U g) (hu : u ∈ positiveRightIdeal H) (v : V) :
    (lieActionSpan (π.comp N.incl)).mkQ (lift ℂ π u v) = 0 := by
  let P := lieActionSpan (π.comp N.incl)
  apply (Submodule.Quotient.mk_eq_zero P).mpr
  have hle : positiveRightIdeal H ≤ P.comap ((LinearMap.applyₗ (R := ℂ) v).comp
      (lift ℂ π).toLinearMap) := by
    rw [positiveRightIdeal, Submodule.span_le]
    rintro _ ⟨n, X, hX, w, rfl⟩
    change lift ℂ π (ι ℂ X * w) v ∈ P
    rw [map_mul, lift_ι_apply, Module.End.mul_apply]
    exact Submodule.mem_iSup_of_mem (⟨X, hN n X hX⟩ : N) ⟨lift ℂ π w v, rfl⟩
  exact hle hu

/-- A parabolic centre projection preserves the scalar action on the positive Lie
coinvariants when all positive eigenspaces act through `N`. -/
theorem normalizerCoinvariantLie_lift_center (hn : ∀ (X : l) (Y : N), ⁅j X, (Y : g)⁆ ∈ N)
    (H : g) (hN : ∀ (n : ℕ) (X : g), ⁅H, X⁆ = ((n + 1 : ℕ) : ℂ) • X → X ∈ N)
    (p : Subalgebra.center ℂ (U g) →ₐ[ℂ] Subalgebra.center ℂ (U l))
    (hp : ∀ z : Subalgebra.center ℂ (U g), (z : U g) -
        LieEnvelopingEquiv.map j (p z : U l) ∈ positiveRightIdeal H)
    (κ : Subalgebra.center ℂ (U g) → ℂ)
    (hκ : ∀ z : Subalgebra.center ℂ (U g), lift ℂ π z = κ z • 1)
    (z : Subalgebra.center ℂ (U g)) :
    lift ℂ (normalizerCoinvariantLie π N j hn) (p z) = κ z • 1 := by
  let P := lieActionSpan (π.comp N.incl)
  have hc : (lift ℂ π).comp (LieEnvelopingEquiv.map j) = lift ℂ (π.comp j) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext X v
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      LieEnvelopingEquiv.map_generator, lift_ι_apply]
  apply LinearMap.ext
  intro q
  obtain ⟨v, rfl⟩ := P.mkQ_surjective q
  have hquot :
      lift ℂ (normalizerCoinvariantLie π N j hn) (p z) (P.mkQ v) =
        P.mkQ (lift ℂ (π.comp j) (p z : U l) v) :=
    quotientLieAction_lift_apply (π.comp j) P (coinvariantSubspace_stable π N j hn) _ v
  rw [hquot]
  have h := positiveRightIdeal_kills_coinvariants π N H hN _ (hp z) v
  change P.mkQ (lift ℂ π ((z : U g) - LieEnvelopingEquiv.map j (p z : U l)) v) = 0 at h
  rw [map_sub, LinearMap.sub_apply, P.mkQ.map_sub, sub_eq_zero, hκ, LinearMap.smul_apply,
    Module.End.one_apply, P.mkQ.map_smul] at h
  have hv := DFunLike.congr_fun hc (p z : U l)
  change lift ℂ π (LieEnvelopingEquiv.map j (p z : U l)) = lift ℂ (π.comp j) (p z : U l) at hv
  rw [hv] at h
  exact h.symm

end Langlands.Algebra.UniversalEnveloping
