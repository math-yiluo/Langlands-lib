import Langlands.Shimura.PEL.HarrisKottwitzMatrixProductRealization
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProductInfinitesimal
import Langlands.Shimura.PEL.HarrisKottwitzMatrixDistinguishedEmbedding

/-! # The signature-matrix packet and the distinguished packet are in bijection -/

noncomputable section

open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u a h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)
  {V₀ : Type a} [AddCommGroup V₀] [Module ℂ V₀]
  (ω : Measure (HarrisUnitaryGroup n I d))
  (μ : Measure (HarrisUnitaryGroup n Unit ()))
  (ν : Measure (harrisMatrixCompactComplement n d))
  (η : Subgroup.center (HarrisUnitaryGroup n I d) →* ℂˣ)
  (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V₀)

local notation "J" => harrisMatrixCompactComplement n d
set_option hygiene false in
local notation "Q" => HarrisMatrixPacketClasses.{u,a,h} n I d ω η ξ
local notation "η₁" => η.comp (harrisMatrixDistinguishedCenterInclusion n d)
local notation "ξ₁" => ξ.comp (harrisFactorLieInclusion n d)
set_option hygiene false in
local notation "P₁" =>
  {R : HarrisMatrixRealRepresentation.{0,h} n Unit () //
    IsHarrisMatrixPacketMember n Unit () μ (η₁) (ξ₁) R}
set_option hygiene false in
local notation "Q₁" => HarrisMatrixPacketClasses.{0,a,h} n Unit () μ (η₁) (ξ₁)

/-- A matrix type `τ` of the compact complement with derivative data `dτ` from which the product
realization `τ ⊗ R` carries distinguished packet members into the packet of `(η, ξ)`: `τ` is
nonzero, continuous, unitary and irreducible; `dτ` is the entrywise derivative of `τ` along
tangent curves and is equivariant for the adjoint action of the compact testing subgroup; `τ` is
the scalar `η` on central elements; `dτ` vanishes on the distinguished factor; and at every other
place `dτ` has the infinitesimal character of `ξ`. -/
def IsHarrisMatrixEligibleType {m : ℕ} (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
    (dτ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ) : Prop :=
  0 < m ∧ Continuous τ ∧ (∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
    (∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ (γ : ℝ → ↥(HarrisUnitaryGroup n I d)) (X : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent γ X → ∀ i l,
        HasDerivAt (fun t => τ ((harrisMatrixUnitaryProductEquiv n d).symm (γ t)).2 i l)
          (dτ X i l) 0) ∧
    (∀ (k : harrisUnitaryCompact n I d) (X : HarrisUnitaryLieAlgebra n I),
      τ ((harrisMatrixUnitaryProductEquiv n d).symm k.val).2 * dτ X =
        dτ ((harrisUnitaryStabilizerPair n I d).ad k X) *
          τ ((harrisMatrixUnitaryProductEquiv n d).symm k.val).2) ∧
    (∀ (c : harrisMatrixCompactComplement n d)
      (hc : (c : ↥(HarrisUnitaryGroup n I d)) ∈ Subgroup.center ↥(HarrisUnitaryGroup n I d)),
      τ c = ((η ⟨c, hc⟩ : ℂˣ) : ℂ) • 1) ∧
    (∀ X, dτ (harrisFactorLieInclusion n d X) = 0) ∧
    (∀ i, i ≠ d → HasCommonInfinitesimalCharacter (ξ.comp (harrisMatrixPlaceLie n I i))
      ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).toAlgHom.toLieHom.comp
        (dτ.comp (harrisMatrixPlaceLie n I i))))

/-- For an eligible compact-complement type, the product realization `R ↦ τ ⊗ R` induces an
injection of the distinguished packet classes into the signature-matrix packet classes. -/
def HarrisMatrixProductPacketEmbeddingStatement [Finite I] : Prop :=
  ω.IsHaarMeasure → μ.IsHaarMeasure → ν.IsHaarMeasure →
    ∀ (m : ℕ) (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
      (dτ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ),
      IsHarrisMatrixEligibleType n d η ξ τ dτ →
      Nonempty (HarrisMatrixPacketClasses.{0,a,h} n Unit () μ
          (η.comp (harrisMatrixDistinguishedCenterInclusion n d))
          (ξ.comp (harrisFactorLieInclusion n d)) ↪
        HarrisMatrixPacketClasses.{u,a,h} n I d ω η ξ)

theorem harrisMatrixProductPacketEmbedding_statement [Finite I] :
    HarrisMatrixProductPacketEmbeddingStatement.{u,a,h} n d ω μ ν η ξ := by
  intro hω hμ hν m τ dτ hel
  obtain ⟨hm, hτ, hτu, hτi, hτd, hτad, hτz, hd, hinf⟩ := hel
  let prod (R : HarrisMatrixRealRepresentation.{0,h} n Unit ()) :
      HarrisMatrixRealRepresentation.{u,h} n I d :=
    harrisMatrixProductRepresentation n d R τ dτ hm hτ hτi hτd hτad
  have hmem (p : P₁) : IsHarrisMatrixPacketMember n I d ω η ξ (prod p.val) := by
    obtain ⟨hds, hcent, hinfR⟩ := p.property
    have hst := harrisMatrixProductRealization_statement n d p.val τ dτ hm hτ hτi hτd hτad hτu
    exact ⟨hst.1 ω μ ν hω hμ hν hds, hst.2.1 η hcent hτz,
      harrisMatrixProductInfinitesimal_statement n d p.val τ dτ ξ hd hinfR hinf⟩
  have hwd (p q : P₁) (h : p.val.IsEquivalent q.val) : (prod p.val).IsEquivalent (prod q.val) := by
    obtain ⟨f, hf⟩ := h
    exact harrisMatrixProductAction_equivalent n d p.val τ q.val f hf
  have hinj (p q : P₁) (h : (prod p.val).IsEquivalent (prod q.val)) :
      p.val.IsEquivalent q.val := by
    have hPu (r : P₁) := inner_harrisMatrixProductAction n d r.val τ r.property.1.1 hτu
    have hM (r : P₁) := harrisMatrixProductMultiplicity_nontrivial n d r.val τ hm hτi
    have h1 : (harrisMatrixMultiplicityRepresentation n d (prod p.val) τ hτ (hPu p) hτu hτi
        (hM p)).IsEquivalent
        (harrisMatrixMultiplicityRepresentation n d (prod q.val) τ hτ (hPu q) hτu hτi (hM q)) :=
      (harrisMatrixMultiplicityEquivalence_statement n d (prod p.val) (prod q.val) τ
      (fun c => hPu p c.val) (fun c => hPu q c.val) hτu hτi (hM p) (hM q)).mpr h
    have hr (r : P₁) :=
      harrisMatrixProductMultiplicity_isEquivalent n d r.val τ dτ hm hτ hτi hτd hτad hτu (hPu r)
        (hM r)
    have E := HarrisMatrixRealRepresentation.isEquivalent_equivalence (n := n) (I := Unit) (d := ())
    exact E.trans (E.symm (hr p)) (E.trans h1 (hr q))
  let qmap (p : P₁) : Q := Quotient.mk _ ⟨prod p.val, hmem p⟩
  let f : Q₁ → Q := Quotient.lift qmap fun p q hpq => Quotient.sound (hwd p q hpq)
  refine ⟨⟨f, fun p q => Quotient.inductionOn₂ p q ?_⟩⟩
  intro p' q' he
  exact Quotient.sound (hinj p' q' (Quotient.exact he))

/-- For an eligible compact-complement type, the classes of the signature-matrix packet are in
bijection with the classes of the distinguished packet at the restricted central and
infinitesimal characters. -/
def HarrisMatrixPacketDistinguishedBijectionStatement [Finite I] [Nontrivial V₀] : Prop :=
  ω.IsHaarMeasure → μ.IsHaarMeasure → ν.IsHaarMeasure →
    ∀ (m : ℕ) (τ : harrisMatrixCompactComplement n d →* Matrix (Fin m) (Fin m) ℂ)
      (dτ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ),
      IsHarrisMatrixEligibleType n d η ξ τ dτ →
      Nonempty (HarrisMatrixPacketClasses.{u,a,h} n I d ω η ξ ≃
        HarrisMatrixPacketClasses.{0,a,h} n Unit () μ
          (η.comp (harrisMatrixDistinguishedCenterInclusion n d))
          (ξ.comp (harrisFactorLieInclusion n d)))

theorem harrisMatrixPacketDistinguishedBijection_statement [Finite I] [Nontrivial V₀] :
    HarrisMatrixPacketDistinguishedBijectionStatement.{u,a,h} n d ω μ ν η ξ := by
  intro hω hμ hν m τ dτ hel
  obtain ⟨f⟩ := harrisMatrixPacketDistinguishedEmbedding_statement n d ω μ ν η ξ hω hμ hν
  obtain ⟨g⟩ := harrisMatrixProductPacketEmbedding_statement n d ω μ ν η ξ hω hμ hν m τ dτ hel
  exact Function.Embedding.antisymm f g

end Langlands.Shimura.KottwitzReal
