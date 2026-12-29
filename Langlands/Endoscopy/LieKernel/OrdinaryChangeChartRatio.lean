import Langlands.Endoscopy.LieKernel.OrdinaryChangeIndices
import Langlands.Endoscopy.LieKernel.OrdinaryChangeRoots
import Langlands.Endoscopy.LieKernel.OrdinaryChangeTransport
import Langlands.Endoscopy.LieKernel.WeilRootChange
import Langlands.Endoscopy.TransferFactor.ADataChangeReduction

/-! # The root formula on a prescribed common Cartan -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis TransferFactor TransferFactor.ADataChange
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
  {G S : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom]
  {ψ ψ' : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {P' : Kernel G ψ'}
  {x : Space G} {z : Space S}

set_option maxHeartbeats 800000 in
/-- Use the prescribed new coordinate for a regular chart in the Weil-index formula. -/
theorem chart_change (hW : WeilRootChangeStatement.{u}) (hG : IsConnectedReductive G)
    (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (X : RegularChart x) (t : lieKernel X.T.toGrp F) (ht : Lie.targetMap X.i F t = (τ x).toMul) :
    let ρ := characterLattice.galoisRepresentation F K X.T
    let R := rootFinset K X.i
    ∃ a a' : splitCharacters F K X.T → Kˣ, IsADatum ρ R a ∧ IsADatum ρ R a' ∧
      (∀ α ∈ R, (a α : K) = chartValue (T := X.T) X.t α ∧
        (a' α : K) = chartValue (T := X.T) t α) ∧ ‖cartanIndex P x‖ = 1 ∧
      P'.gamma * cartanIndex P x = P.gamma * cartanIndex P' x *
        (NormSigns.product ρ R (fun α => a' α / a α) : ℂ) := by
  obtain ⟨t', a, a', ht', ha, ha', hv, hn, _, h⟩ :=
    (hW (K := K) G hG ψ ψ' P P' τ hτ x X.regular).2 X
  have he := X.targetMap_injective (ht'.trans ht.symm)
  subst t'
  refine ⟨a, a', ha, ha', hv, hn, ?_⟩
  rw [NormSigns.coe_product]
  exact h

set_option maxHeartbeats 1100000 in
/-- Transfer the local formula to the target torus, including the product over roots. -/
theorem chart_change_on_target (hW : WeilRootChangeStatement.{u}) (hG : IsConnectedReductive G)
    (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (X : RegularChart x) (Z : RegularChart z) (f : X.T ≅ Z.T)
    (t : lieKernel X.T.toGrp F) (ht : Lie.targetMap X.i F t = (τ x).toMul)
    (u : lieKernel Z.T.toGrp F)
    (hf : Lie.targetMap (CommGroupScheme.groupHom f.hom) F X.t = Z.t)
    (hf' : Lie.targetMap (CommGroupScheme.groupHom f.hom) F t = u)
    {R : Kernel S ψ} {R' : Kernel S ψ'}
    {e e' : Cartan G x ≃ₗ[F] Cartan S z} (hc : CompatibleAt P R x z e)
    (hc' : CompatibleAt P' R' x z e') (L : Finset (splitCharacters F K Z.T))
    (hL : ∀ α, splitCharactersCongr K f.symm α ∈ rootFinset K X.i ↔ α ∈ L)
    (hg : ∀ σ, ∀ α ∈ L, characterLattice.galoisRepresentation F K Z.T σ α ∈ L)
    (A A' : splitCharacters F K Z.T → Kˣ)
    (hv : ∀ α ∈ L, (A α : K) = chartValue (T := Z.T) Z.t α)
    (hv' : ∀ α ∈ L, (A' α : K) = chartValue (T := Z.T) u α) :
    P'.gamma * cartanIndex R z = P.gamma * cartanIndex R' z *
      (NormSigns.product (characterLattice.galoisRepresentation F K Z.T) L
        (fun α => A' α / A α) : ℂ) := by
  have := X.isAffineHom
  have := Z.isAffineHom
  obtain ⟨a, a', ha, ha', hval, _, h⟩ := chart_change (K := K) hW hG τ hτ X t ht
  rw [cartanIndex_eq hc, cartanIndex_eq hc']
  suffices hp : NormSigns.product (characterLattice.galoisRepresentation F K Z.T) L
        (fun α => A' α / A α) = NormSigns.product (characterLattice.galoisRepresentation F K X.T)
          (rootFinset K X.i) (fun α => a' α / a α) by rw [hp]; exact h
  refine NormSigns.product_congr (splitCharactersCongr K f.symm)
    (splitCharactersCongr_galois f.symm) hL hg ?_ (fun σ _ hα => ha.div_galois ha' σ hα)
  intro α hα
  obtain ⟨h₁, h₂⟩ := hval _ ((hL α).mpr hα)
  have ha₁ : a (splitCharactersCongr K f.symm α) = A α := Units.ext <|
    h₁.trans ((chartValue_pullback f hf α).trans (hv α hα).symm)
  have ha₂ : a' (splitCharactersCongr K f.symm α) = A' α := Units.ext <|
    h₂.trans ((chartValue_pullback f hf' α).trans (hv' α hα).symm)
  rw [ha₁, ha₂]

end Langlands.Endoscopy.LieKernel
