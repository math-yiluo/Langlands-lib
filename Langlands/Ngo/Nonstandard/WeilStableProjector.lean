import Langlands.Ngo.Nonstandard.StableNorm
import Langlands.Geometry.Perverse.ArithmeticVanishingProof
import Langlands.Correspondence.Laumon.WeilRealizationFullyFaithfulProof
import WeilConjectures.CategoryTheory.Endofunctor.IsoAlgebraDerivedRightAdjointLift

/-! # Frobenius descent of the stable projector -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u v
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse CategoryTheory.Endofunctor

attribute [local instance 30000] adicDerived

variable {Γ : Type v}

section Transport

variable {A B C D T : Type*} [Category A] [Category B] [Category C] [Category D] [Category T]
  {G : A ⥤ B} {U : B ⥤ D} {E : D ⥤ T} [E.Full] {P : A ⥤ C} {I : C ⥤ T}
  (a : G ⋙ U ⋙ E ≅ P ⋙ I) {K : A}

/-- Transport along the comparison and the equivalence of coefficient models. -/
private def transportEnd (f : P.obj K ⟶ P.obj K) : U.obj (G.obj K) ⟶ U.obj (G.obj K) :=
  E.preimage (a.hom.app K ≫ I.map f ≫ a.inv.app K)

private theorem descend_sum [G.Full] [I.Faithful] [Preadditive C] [Preadditive D]
    [Preadditive T] [E.Additive] [I.Additive] [Fintype Γ]
    (f : Γ → (P.obj K ⟶ P.obj K))
    (h : ∃ w : G.obj K ⟶ G.obj K, U.map w = ∑ g, transportEnd a (f g)) :
    ∃ q : K ⟶ K, P.map q = ∑ g, f g := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨q, rfl⟩ := G.map_surjective w
  refine ⟨q, I.map_injective ?_⟩
  apply (cancel_epi (a.hom.app K)).mp
  have hn := a.hom.naturality q
  simp only [Functor.comp_map] at hn
  rw [← hn, hw, E.map_sum, Preadditive.sum_comp, I.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [transportEnd, E.map_preimage, Category.assoc, Category.assoc, a.inv_hom_id_app]
  erw [Category.comp_id]

end Transport

section Frobenius

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

local instance (priority := 31000) (Z : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (AdicSheaf ℓ Z) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

local instance (priority := 31000) :
    HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ Y) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

/-- Frobenius permutes the indicated family on the underlying geometric complex. -/
def FrobeniusPermutes (B : WeilComplex k ℓ Y)
    (m : Γ → (WeilComplex.forget.obj B ⟶ WeilComplex.forget.obj B)) : Prop :=
  let F := WeilSheaf.frobeniusPullback k ℓ Y
  let θ := (IsoAlgebra.derivedStrIso F).hom.app B.obj
  ∃ τ : Equiv.Perm Γ, ∀ g, θ ≫ m g = F.mapDerivedCategory.map (m (τ g)) ≫ θ

theorem FrobeniusPermutes.lift_sum [Fintype Γ] {B : WeilComplex k ℓ Y}
    {m : Γ → (WeilComplex.forget.obj B ⟶ WeilComplex.forget.obj B)}
    (h : FrobeniusPermutes B m) : ∃ w : B ⟶ B, WeilComplex.forget.map w = ∑ g, m g := by
  let F := WeilSheaf.frobeniusPullback k ℓ Y
  let θ := (IsoAlgebra.derivedStrIso F).hom.app B.obj
  obtain ⟨τ, hτ⟩ := h
  have he : θ ≫ (∑ g, m g) = F.mapDerivedCategory.map (∑ g, m g) ≫ θ := by
    erw [Preadditive.comp_sum, F.mapDerivedCategory.map_sum, Preadditive.sum_comp]
    exact Fintype.sum_equiv τ _ _ hτ
  obtain ⟨w, hw⟩ := IsoAlgebra.exists_forget_mapDerivedCategory_map_eq F
    (A := B.obj) (B := B.obj) (∑ g, m g) he
  exact ⟨⟨w⟩, hw⟩

end Frobenius

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [CommGroup Γ] {A : Heart ℓ X.left}

/-- The geometric action transported to the carrier of Weil realization. -/
def onWeilCarrier (ρ : Γ →* End ((stablePull ℓ X).obj A)) (g : Γ) :
    WeilComplex.forget.obj ((weilRealization k ℓ X).obj A.obj) ⟶
      WeilComplex.forget.obj ((weilRealization k ℓ X).obj A.obj) :=
  transportEnd (E := (adicSheafDerivedEquivCondensedMod ℓ X.hom.geometricFiber).functor)
    (geometricRealizationIso ℓ X) (K := A.obj) (ρ g).asHom

/-- The geometric action is permuted by the canonical Frobenius structure. -/
def FrobeniusNormalizes (ρ : Γ →* End ((stablePull ℓ X).obj A)) : Prop :=
  FrobeniusPermutes ((weilRealization k ℓ X).obj A.obj) (onWeilCarrier ℓ X ρ)

variable {ℓ X} [Fintype Γ] {ρ : Γ →* End ((stablePull ℓ X).obj A)}

/-- The norm lifts to an arithmetic endomorphism by Weil realization. -/
theorem FrobeniusNormalizes.normDescends (h : FrobeniusNormalizes ℓ X ρ) : NormDescends ℓ X ρ := by
  have : (weilRealization k ℓ X).Full := (weilRealizationFullyFaithful k ℓ X).1
  have : (adicSheafDerivedEquivCondensedMod ℓ X.hom.geometricFiber).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  obtain ⟨q, hq⟩ := descend_sum
    (E := (adicSheafDerivedEquivCondensedMod ℓ X.hom.geometricFiber).functor)
    (geometricRealizationIso ℓ X) (K := A.obj)
    (fun g => (ρ g).asHom) (FrobeniusPermutes.lift_sum h)
  exact ⟨⟨q⟩, hq⟩

/-- Frobenius need only permute the action maps in each degree for the
arithmetic stable grading to exist. -/
theorem stableGrading_of_frobenius {K : ℤ → Heart ℓ X.left}
    {σ : ∀ n, Γ →* End ((stablePull ℓ X).obj (K n))}
    (h : ∀ n, FrobeniusNormalizes ℓ X (σ n)) : ∃ B, IsStableGrading ℓ X K σ B :=
  stableGrading_of_norm fun n => (h n).normDescends

end Langlands.Ngo.Nonstandard
