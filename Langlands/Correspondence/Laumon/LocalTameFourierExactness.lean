import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity
import Langlands.Correspondence.Laumon.LocalTameFourierReduction
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Exactness and continuous models for arbitrary local Fourier systems

A lisse short exact sequence gives the distinguished triangle of its degree-zero inputs.
Canonicity at the closed pair then gives exactness and continuous models for every compatible
system.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 600000 in
/-- Exactness on distinguished triangles of lisse inputs gives exactness of the tame
stalk maps for every compatible system. -/
theorem tameLocalFourierStalkExactness_of_localFourierExact
    (h : LocalFourierExactStatement.{u}) : TameLocalFourierStalkExactness.{u} := by
  intro k _ _ ℓ _ _ ψ hψ φ S A B C _ _ _ f g hfg hSE
  obtain ⟨S₀, hS₀⟩ := h k ℓ ψ hψ
  have hD := hSE.map_of_exact (ProEtale.adicSheafEquivCondensedMod ℓ (puncturedEnd k .zero)).functor
  obtain ⟨hf, hg, hex⟩ := hS₀ φ A B C
    ((DerivedCategory.singleFunctor _ 0).map
      ((ProEtale.adicSheafEquivCondensedMod ℓ (puncturedEnd k .zero)).functor.map f))
    ((DerivedCategory.singleFunctor _ 0).map
      ((ProEtale.adicSheafEquivCondensedMod ℓ (puncturedEnd k .zero)).functor.map g))
    hD.singleδ hD.singleTriangle_distinguished
  have hmap {P Q : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)} (w : P.obj ⟶ Q.obj) :
      localFourierLisseMap ℓ ψ φ S w = localFourierLisseMap ℓ ψ φ S₀ w :=
    localFourierStalkMap_eq_of_systems ℓ ψ φ S S₀ _
  rw [hmap f, hmap g]
  exact ⟨hf, hg, LinearMap.exact_iff.mpr hex.symm⟩

set_option maxHeartbeats 600000 in
/-- Continuous models for a system realizing concentration give continuous models for
every compatible system. -/
theorem tameLocalFourierContinuousStalk_of_localFourierConcentration
    (h : LocalFourierConcentrationStatement.{u}) : TameLocalFourierContinuousStalkStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ φ S V _
  obtain ⟨S₀, hS₀⟩ := h k ℓ ψ hψ
  have hact : localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V) =
      localFourierStalkAction ℓ ψ φ S₀ (localFourierInput ℓ V) :=
    funext (localFourierStalkAction_eq_of_systems ℓ ψ φ S S₀ (localFourierInput ℓ V))
  rw [hact]
  exact (hS₀ φ V).2.2

/-- The tame local Fourier theorem follows from exactness and concentration of the local
transforms, a line subobject after constant extension, the constant-extension comparison and
the case of lines. -/
def TameLocalFourierReductionStatement : Prop :=
  LocalFourierExactStatement.{u} → LocalFourierConcentrationStatement.{u} →
    TameLisseLineAfterConstantExtensionStatement.{u} →
    TameLocalFourierConstantExtensionStatement.{u} →
    TameLocalFourierLineStatement.{u} → LocalFourierTameVanishingStatement.{u}

/-- Exactness and concentration supply the first two inputs of `tameLocalFourierDevissage`. -/
theorem tameLocalFourierReduction : TameLocalFourierReductionStatement.{u} :=
  fun hExact hConc hFiltration hBase hLine =>
    tameLocalFourierDevissage (tameLocalFourierStalkExactness_of_localFourierExact hExact)
      (tameLocalFourierContinuousStalk_of_localFourierConcentration hConc) hFiltration hBase hLine

end Langlands.Henniart.Laumon
