import Langlands.Ngo.Nonstandard.StableGrading
import WeilConjectures.SixFunctors.ProEtale.Adic.PadicIntIsogenyLisse

/-! # The norm of the geometric component action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u v
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem invert_card {Y : Scheme.{u}} (B : Db ℓ Y) (n : ℕ) (hn : n ≠ 0) :
    IsIso (n • 𝟙 B) := by
  let : HasDerivedCategory.{u + 1} (AdicSheaf ℓ Y) :=
    HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _
  let E := adicSheafDerivedEquivCondensedMod ℓ Y
  let R := (boundedConstructible (coeff ℓ Y)).ι ⋙ E.inverse
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  rw [← isIso_iff_of_reflects_iso _ R, R.map_nsmul, R.map_id]
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro i
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, ← natCast_zsmul]
  exact isIso_zsmul_id_adicSheaf ℓ _ (by exact_mod_cast hn)

variable {Γ : Type v} [CommGroup Γ] [Fintype Γ]
    {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {A : Heart ℓ X.left}

/-- Only the sum of the geometric endomorphisms has to lift to an
arithmetic endomorphism. -/
def NormDescends (ℓ : ℕ) [Fact ℓ.Prime] (X : Over (Spec (.of k))) {A : Heart ℓ X.left}
    (ρ : Γ →* End ((stablePull ℓ X).obj A)) : Prop :=
  ∃ q : A ⟶ A, (stablePull ℓ X).map q = ∑ g, (ρ g).asHom

variable {ρ : Γ →* End ((stablePull ℓ X).obj A)}

private theorem norm_fixed {Y : Scheme.{u}} {B : Db ℓ Y} (σ : Γ →* End B) (g : Γ) :
    (∑ t, (σ t).asHom) ≫ (σ g).asHom = ∑ t, (σ t).asHom := by
  rw [Preadditive.sum_comp]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun t => by
    change (σ t).asHom ≫ (σ g).asHom = (σ (g * t)).asHom
    rw [map_mul]; rfl

private theorem cancel_card {Y : Scheme.{u}} {B C : Db ℓ Y} {f g : C ⟶ B}
    (n : ℕ) (hn : n ≠ 0) (h : n • f = n • g) : f = g := by
  have := invert_card B n hn
  apply (cancel_mono (n • 𝟙 B)).mp
  simpa only [Preadditive.comp_nsmul, Category.comp_id] using h

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- Divide the descended norm by the group order in characteristic zero.
This construction also applies when the coefficient prime divides the order. -/
theorem NormDescends.projector (h : NormDescends ℓ X ρ) :
    ∃ p, IsStableProjector ℓ X ρ p := by
  obtain ⟨q, hq⟩ := h
  let F := stablePull ℓ X
  have : (pull ℓ X.hom.geometricFiberProj).Additive := by unfold pull; infer_instance
  have : F.Additive := by unfold F stablePull; infer_instance
  let d := Fintype.card Γ
  have hd : d ≠ 0 := Fintype.card_ne_zero
  have : IsIso (d • 𝟙 A) := by
    rw [← isIso_iff_of_reflects_iso _ (heart ℓ X.left).ι, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact invert_card _ _ hd
  let p := inv (d • 𝟙 A) ≫ q
  have hp : d • p = q := by
    change d • (inv (d • 𝟙 A) ≫ q) = q
    rw [← Preadditive.nsmul_comp, ← Category.id_comp (inv (d • 𝟙 A)),
      ← Preadditive.nsmul_comp, IsIso.hom_inv_id, Category.id_comp]
  have hsum : d • F.map p = ∑ g, (ρ g).asHom := by rw [← F.map_nsmul, hp]; exact hq
  refine ⟨p, fun g => ?_, fun E j hj => ?_⟩
  · apply cancel_card d hd
    rw [← Preadditive.nsmul_comp, hsum]
    exact norm_fixed ρ g
  · apply cancel_card d hd
    rw [← Preadditive.comp_nsmul, hsum, Preadditive.comp_sum]
    simp only [hj, Finset.sum_const, Finset.card_univ, d]

/-- The stable part exists arithmetically for a finite geometric action
whose norm descends in each degree. -/
theorem stableGrading_of_norm {K : ℤ → Heart ℓ X.left}
    {σ : ∀ n, Γ →* End ((stablePull ℓ X).obj (K n))}
    (h : ∀ n, NormDescends ℓ X (σ n)) : ∃ B, IsStableGrading ℓ X K σ B :=
  exists_stableGrading fun n => (h n).projector

end Langlands.Ngo.Nonstandard
