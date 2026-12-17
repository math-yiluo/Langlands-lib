import Langlands.Ngo.DeckCharacterAction
import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Local.LieDefect
import Langlands.Representation.DeckInvariants

/-! # Descent of the split normalization defect to invariant Lie tensors -/

noncomputable section
set_option autoImplicit false

universe u v w z

open AlgebraicGeometry CategoryTheory Langlands.AlgebraicGeometry
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo

variable {K : Type u} [Field K] {ι : Type v} {M : Type u} {N : Type z}
  [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}
  {Θ : Type w} [Group Θ] (act : Θ →* P.Aut)

/-- The dual of the deck action restricts to the local toral Lie representation. -/
theorem dualDeckAction_inl (w : P.weylGroup) (v : Local.toralLie K M) :
    dualLatticeAction K (deckCharacterAction act) (SemidirectProduct.inl w) v =
      Local.toralLieRepresentation K P w v := by
  change (((deckCharacterAction act (SemidirectProduct.inl w)⁻¹).baseChange ℤ K M M).dualMap) v = _
  rw [← map_inv, deckCharacterAction_inl]
  rfl

variable [Finite Θ] {Y Z : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of K)) (ξ : Z ⟶ Y)
  (ρ : SemidirectProduct P.weylGroup Θ (weylAction act) →* Aut Y)
  (σ : SemidirectProduct P.weylGroup Θ (weylAction act) →* Aut Z)
  (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom)
  (hρ : ∀ g, (ρ g).asIso.hom ≫ y = y)
  {I : Type*} (a : I → toralInvariants K P →ₐ[K] PowerSeries K)
  [∀ i, Module.Finite (PowerSeries K) (Local.cameralAlgebra (a i))]
  (e : NormalizationDefectSections y ξ ≃ₗ[K] ∀ i, Θ → Local.normalizationQuotient (a i))
  (he : ∀ (g : SemidirectProduct P.weylGroup Θ (weylAction act)) m i θ,
    e (normalizationDefectMap (ρ g⁻¹).asIso.hom (σ g⁻¹).asIso.hom (hσ g⁻¹) (hρ g⁻¹) m) i θ =
      Local.quotientAction (a i) (weylAction act θ g.left) (e m i (θ * g.right)))

/-- A decomposition of the sections over a finite set of framed discs, with their
inverse deck coordinates, identifies the global fixed tensors with one copy of
the local Lie defect per disc. -/
def deckLieDefectEquiv [Finite I] :
    normalizationDefectInvariants K y ξ ρ σ hσ hρ (dualLatticeAction K (deckCharacterAction act))
      ≃ₗ[K] ∀ i, Local.lieDefect (a i) :=
  Langlands.Representation.deckInvariantsEquiv (dualLatticeAction K (deckCharacterAction act)) e
    (fun g => normalizationDefectMap (ρ g⁻¹).asIso.hom (σ g⁻¹).asIso.hom (hσ g⁻¹) (hρ g⁻¹))
    (fun i => Local.quotientAction (a i)) (Local.toralLieRepresentation K P)
    (dualDeckAction_inl act) he

private theorem rank_product [Fintype I] (L : I → Type*)
    [∀ i, AddCommGroup (L i)] [∀ i, Module K (L i)] [∀ i, Module.Finite K (L i)] :
    Module.finrank K (∀ i, L i) = ∑ i, Module.finrank K (L i) :=
  Module.finrank_pi_fintype K

include he in
theorem deckLieDefect_sum [Fintype I] [∀ i, Module.Finite K (Local.lieDefect (a i))] :
    equivariantNormalizationDefect K y ξ ρ σ hσ hρ (dualLatticeAction K (deckCharacterAction act)) =
      ∑ i, Local.lieDefectDimension (a i) := by
  unfold equivariantNormalizationDefect
  rw [(deckLieDefectEquiv act y ξ ρ σ hσ hρ a e he).finrank_eq]
  exact rank_product (K := K) (fun i => Local.lieDefect (a i))

end Langlands.Ngo
