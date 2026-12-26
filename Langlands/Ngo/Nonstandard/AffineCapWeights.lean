import Langlands.Ngo.Nonstandard.DiagonalGerms
import Langlands.Geometry.Perverse.WeilVanishingProof

/-! # The affine part of the diagonal cap action vanishes by weights -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj TensorProduct DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]

private local instance (priority := 31000) (Z : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (AdicSheaf ℓ Z) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

/-- The geometric stalk of an underlying adic complex in ordinary degree `m`. -/
def capWeilStalk (ℓ : ℕ) [Fact ℓ.Prime] {Z : Scheme.{u}} (z : Z) (m : ℤ) :
    DerivedCategory (AdicSheaf ℓ Z) ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ) :=
  (adicSheafDerivedEquivCondensedMod ℓ Z).functor ⋙
    DerivedCategory.homologyFunctor (Modules ℓ Z) m ⋙ fiber ℓ Z z

/-- A tensor factor of weight at most minus two cannot act geometrically
between successive pure degrees. -/
theorem affine_cap_forget_zero {R : WeilComplex k ℓ Y} {K : ℤ → WeilComplex k ℓ Y}
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ} (hR : R.IsMixedOfWeightsAtMost ι (-2))
    (hK : ∀ n : ℤ, WeilPure ι (w + n) (K n)) (n : ℤ)
    (f : weilTensor R (K n) ⟶ K (n - 1)) : WeilComplex.forget.map f = 0 := by
  have ht := (tensorWeights k ℓ Y ι (-2) (w + n) R (K n) hR).1 (hK n).1
  have h := (tensorWeights k ℓ Y ι _ (w + ((n - 1 : ℤ) : ℝ)) (weilTensor R (K n))
    (K (n - 1)) ht).2 (hK (n - 1)).2
  apply ((weilVanishing k ℓ Y).2 (weilTensor R (K n)) (K (n - 1))).1 _ f
  exact (h.2 0).2 (by push_cast; linarith)

variable {X : Scheme.{u}} {x : X} {T : Modules ℓ X} {A C : Db ℓ X}
    {B P : ℤ → Heart ℓ X} {W : Type (u+1)} [AddCommGroup W] [Module (PadicAlgCl ℓ) W]

/-- On the affine part each column of the diagonal operator is obtained
from a Weil morphism on a finite-field model. The two identifications
compare ordinary stalks of the target and of the tensor source. -/
def HasAffineCapComparison (c : Retract C A) (s : ∀ n, Retract (B n) (P n))
    (e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)) (j : ℤ)
    (r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W)
    (D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x))
    (R : WeilComplex k ℓ Y) (K : ℤ → WeilComplex k ℓ Y)
    (y : (Y ↘ Spec (.of k)).geometricFiber) : Prop :=
  let H := capWeilStalk ℓ y (-j)
  let L := fun n => stalkSpace ℓ (B n).obj x (-j)
  let F := PadicAlgCl ℓ
  ∀ n : ℤ, ∃ (f : weilTensor R (K n) ⟶ K (n - 1))
    (u : (LinearMap.ker r ⊗[F] L n) ≃ₗ[F] H.obj (WeilComplex.forget.obj (weilTensor R (K n))))
    (v : H.obj (WeilComplex.forget.obj (K (n - 1))) ≃ₗ[F] L (n - 1)),
    ∀ (t : LinearMap.ker r) (z : L n),
      capRowOut c s e j (D t (capRowIn c s e j (DirectSum.of L n z))) =
        DirectSum.of L (n - 1) (v (H.map (WeilComplex.forget.map f) (u (t ⊗ₜ[F] z))))

variable {c : Retract C A} {s : ∀ n, Retract (B n) (P n)}
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)} {j : ℤ}
    {r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W}
    {D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)}
    {R : WeilComplex k ℓ Y} {K : ℤ → WeilComplex k ℓ Y} {y : (Y ↘ Spec (.of k)).geometricFiber}

/-- Vanishing on each column gives the affine radical condition on the row. -/
theorem HasAffineCapComparison.kills (h : HasAffineCapComparison c s e j r D R K y)
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ} (hR : R.IsMixedOfWeightsAtMost ι (-2))
    (hK : ∀ n : ℤ, WeilPure ι (w + n) (K n)) : KillsAffineBlock c s e j r D := by
  intro t ht z
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw, add_zero]
  | of n z =>
    obtain ⟨f, u, v, hcap⟩ := h n
    have he := hcap ⟨t, LinearMap.mem_ker.mpr ht⟩ z
    rw [affine_cap_forget_zero hR hK n f] at he
    have : (adicSheafDerivedEquivCondensedMod ℓ (Y ↘ Spec (.of k)).geometricFiber).functor.Additive :=
      Functor.additive_of_preserves_binary_products _
    have : (capWeilStalk ℓ y (-j)).PreservesZeroMorphisms := by
      unfold capWeilStalk
      infer_instance
    have hz {M N : ModuleCat.{u+1} (PadicAlgCl ℓ)} (a : M) : (0 : M ⟶ N) a = 0 := rfl
    rw [Functor.map_zero, hz, map_zero, map_zero] at he
    exact he

end Langlands.Ngo.Nonstandard
