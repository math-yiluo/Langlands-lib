import Langlands.Shimura.PEL.HarrisKottwitzCompactTypeUniqueness
import Langlands.Shimura.PEL.HarrisKottwitzMatrixComplementType
import Langlands.Shimura.PEL.HarrisKottwitzMatrixMultiplicityEquivalence
import Langlands.Shimura.PEL.HarrisKottwitzMatrixMultiplicityPacket

/-! # The signature-matrix packet embeds in the distinguished packet -/

noncomputable section

open Langlands.Archimedean MeasureTheory
open scoped BigOperators InnerProductSpace Matrix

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
local notation "P" =>
  {R : HarrisMatrixRealRepresentation.{u,h} n I d // IsHarrisMatrixPacketMember n I d ω η ξ R}
set_option hygiene false in
local notation "Q" => HarrisMatrixPacketClasses.{u,a,h} n I d ω η ξ
local notation "η₁" => η.comp (harrisMatrixDistinguishedCenterInclusion n d)
local notation "ξ₁" => ξ.comp (harrisFactorLieInclusion n d)
set_option hygiene false in
local notation "Q₁" => HarrisMatrixPacketClasses.{0,a,h} n Unit () μ (η₁) (ξ₁)

private theorem sharedComplementType [Finite I] [Nontrivial V₀]
    (P₀ : {R : HarrisMatrixRealRepresentation.{u,h} n I d // IsHarrisMatrixPacketMember n I d ω η ξ R}) :
    ∃ (m : ℕ) (τ : J →* Matrix (Fin m) (Fin m) ℂ), Continuous τ ∧
      (∀ c, τ c ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      (∀ W : Submodule ℂ (Fin m → ℂ), (∀ c, ∀ v ∈ W, τ c *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∀ p : P, Nontrivial (multiplicitySpace p.val.action J τ) := by
  let R₀ := P₀.val
  obtain ⟨X₀, hA₀, hfin₀, hK₀⟩ := exists_harrisMatrixComplementAtom n d R₀
  let _ : FiniteDimensional ℂ X₀.toSubmodule := hfin₀
  let m := Module.finrank ℂ X₀.toSubmodule
  let b := stdOrthonormalBasis ℂ X₀.toSubmodule
  have hstab₀ (c : J) (v : R₀.Space) (hv : v ∈ X₀.toSubmodule) : R₀.action c.val v ∈ X₀.toSubmodule :=
    X₀.apply_mem_toSubmodule c hv
  let τ := subspaceMatrixHom R₀.action J b hstab₀
  refine ⟨m, τ, ?_, subspaceMatrixHom_mem_unitaryGroup b hstab₀ (fun c => P₀.property.1.1 c.val), ?_, ?_⟩
  · apply continuous_matrix
    intro i j
    change Continuous fun c : J => ⟪(b i : R₀.Space), R₀.action c.val (b j : R₀.Space)⟫_ℂ
    exact continuous_const.inner (R₀.continuous_action.comp
      (continuous_subtype_val.prodMk continuous_const))
  · apply subspaceMatrixHom_irreducible b hstab₀
    intro W hWX hW
    let Y : Subrepresentation (normCompactRepresentation J R₀.action) :=
      ⟨W, fun c v hv => hW c v hv⟩
    rcases hA₀.le_iff.mp (show Y ≤ X₀ from hWX) with he | he
    · exact Or.inl (congrArg Subrepresentation.toSubmodule he)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule he)
  · intro p
    let R := p.val
    obtain ⟨X, hA, hfin, hK⟩ := exists_harrisMatrixComplementAtom n d R
    let _ : FiniteDimensional ℂ X.toSubmodule := hfin
    obtain ⟨e, he⟩ := harrisCompactTypeUniqueness_statement n d R₀ X₀ R X ξ hK₀ hK hA₀ hA
      P₀.property.2.2 p.property.2.2
    have hmul (c : J) (j : Fin m) :
        X₀.toRepresentation c (b j) = ∑ i, τ c i j • b i := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      exact apply_basis_eq_sum_hom b hstab₀ c j
    let x : multiplicitySpace R.action J τ :=
      ⟨WithLp.toLp 2 fun j => (e (b j) : R.Space), by
        intro c j
        change R.action c.val (e (b j) : R.Space) = ∑ i, τ c i j • (e (b i) : R.Space)
        have h := he c (b j)
        rw [hmul] at h
        simp only [map_sum, map_smul] at h
        have hh := congrArg (fun y : X.toSubmodule => (y : R.Space)) h
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hh
        change (∑ i, τ c i j • (e (b i) : R.Space)) =
          R.action c.val (e (b j) : R.Space) at hh
        exact hh.symm⟩
    let _ : Nontrivial X₀.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
      (fun heq => hA₀.ne_bot (Subrepresentation.toSubmodule_injective heq))
    have hm : 0 < m := Module.finrank_pos
    let i : Fin m := ⟨0, hm⟩
    refine ⟨⟨x, 0, fun heq => ?_⟩⟩
    have hz := congrArg (fun y : multiplicitySpace R.action J τ => y.val i) heq
    have hzero : e (b i) = 0 := Subtype.ext hz
    exact b.orthonormal.ne_zero i (e.injective (hzero.trans (map_zero e).symm))

/-- The classes of a signature-matrix packet inject into the distinguished
matrix packet at the restricted central and infinitesimal characters. -/
def HarrisMatrixPacketDistinguishedEmbeddingStatement [Finite I] [Nontrivial V₀] : Prop :=
  ω.IsHaarMeasure → μ.IsHaarMeasure → ν.IsHaarMeasure →
    Nonempty (HarrisMatrixPacketClasses.{u,a,h} n I d ω η ξ ↪
      HarrisMatrixPacketClasses.{0,a,h} n Unit () μ (η₁) (ξ₁))

theorem harrisMatrixPacketDistinguishedEmbedding_statement [Finite I] [Nontrivial V₀] :
    HarrisMatrixPacketDistinguishedEmbeddingStatement.{u,a,h} n d ω μ ν η ξ := by
  classical
  intro hω hμ hν
  by_cases hp : Nonempty P
  · obtain ⟨m, τ, hτ, hτu, hτi, hM⟩ := sharedComplementType n d ω η ξ hp.some
    let dist (p : P) := harrisMatrixMultiplicityRepresentation n d p.val τ hτ p.property.1.1 hτu hτi (hM p)
    have hmem (p : P) : IsHarrisMatrixPacketMember n Unit () μ (η₁) (ξ₁) (dist p) :=
      harrisMatrixMultiplicityPacket_statement n d p.val τ hτ hτu hτi (hM p) ω μ ν η ξ hω hμ hν p.property
    have hequiv (p q : P) : (dist p).IsEquivalent (dist q) ↔ p.val.IsEquivalent q.val :=
      harrisMatrixMultiplicityEquivalence_statement n d p.val q.val τ
        (fun c => p.property.1.1 c.val) (fun c => q.property.1.1 c.val) hτu hτi (hM p) (hM q)
    let qmap (p : P) : Q₁ := Quotient.mk _ ⟨dist p, hmem p⟩
    let f : Q → Q₁ := Quotient.lift qmap fun p q hpq => Quotient.sound ((hequiv p q).mpr hpq)
    refine ⟨⟨f, fun p q => Quotient.inductionOn₂ p q ?_⟩⟩
    intro p' q' he
    exact Quotient.sound ((hequiv p' q').mp (Quotient.exact he))
  · let _ : IsEmpty Q := ⟨fun q => Quotient.inductionOn q fun p => hp ⟨p⟩⟩
    exact ⟨Function.Embedding.ofIsEmpty⟩

end Langlands.Shimura.KottwitzReal
