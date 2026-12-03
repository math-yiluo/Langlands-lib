import Langlands.Analysis.Local.CompactQuotientDiscreteDecompositionStatement
import Langlands.Representation.Archimedean.GKModule
import Langlands.Shimura.Unitary.HarrisUnitarySmoothQuotient

/-! # Matsushima's cohomology decomposition for the norm-one group -/

noncomputable section

open MeasureTheory
open scoped Classical DirectSum

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration

local instance (V : Type) [AddCommGroup V] [Module ℂ V] : LieRing (Module.End ℂ V) :=
  LieRing.ofAssociativeRing

variable (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I)

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "P" => harrisUnitaryStabilizerPair n I d

local instance quotientBorel (Δ : Subgroup (HarrisUnitaryGroup n I d)) :
    MeasurableSpace (LeftQuotient Δ) := borel (LeftQuotient Δ)

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "R∞" => harrisUnitarySmoothCompactAction n I d Δ

local instance : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

/-- The unitary right regular representation on the actual square-integrable quotient
and its embedding of smooth functions. -/
structure HarrisUnitaryQuotientL2 where
  measure : Measure (LeftQuotient Δ)
  finite : IsFiniteMeasure measure
  rightAction : G¹ →* (Lp ℂ 2 measure →L[ℂ] Lp ℂ 2 measure)
  rightAction_apply : ∀ g (f : Lp ℂ 2 measure),
    (rightAction g f : LeftQuotient Δ → ℂ) =ᵐ[measure] fun q => f (rightTranslate Δ g q)
  inner_preserving : ∀ g (f h : Lp ℂ 2 measure),
    inner ℂ (rightAction g f) (rightAction g h) = inner ℂ f h
  orbit_continuous : ∀ f : Lp ℂ 2 measure, Continuous (fun g => rightAction g f)
  smoothEmbedding : S∞ →ₗ[ℂ] Lp ℂ 2 measure
  smoothEmbedding_injective : Function.Injective smoothEmbedding
  smoothEmbedding_apply : ∀ f : S∞, (smoothEmbedding f : LeftQuotient Δ → ℂ) =ᵐ[measure] f.val
  smoothEmbedding_equivariant : ∀ g (f : S∞),
    smoothEmbedding (harrisUnitarySmoothRightAction n I d Δ g f) = rightAction g (smoothEmbedding f)

variable (L : HarrisUnitaryQuotientL2 n I d Δ)
  (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ))

/-- A Hilbert constituent of the actual right regular representation and its
compact-finite smooth module with the restricted Lie and compact actions. -/
structure HarrisUnitaryMatsushimaSummand where
  hilbert : Submodule ℂ (Lp ℂ 2 L.measure)
  hilbert_closed : IsClosed (hilbert : Set (Lp ℂ 2 L.measure))
  hilbert_invariant : ∀ g f, f ∈ hilbert → L.rightAction g f ∈ hilbert
  hilbert_nonzero : hilbert ≠ ⊥
  hilbert_irreducible : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ hilbert →
    IsClosed (T : Set (Lp ℂ 2 L.measure)) →
    (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = hilbert
  space : Submodule ℂ S∞
  space_eq : space = hilbert.comap L.smoothEmbedding ⊓ (FiniteVectors.subrepresentation R∞).toSubmodule
  compactAction : Representation ℂ Kc space
  lieAction : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ space
  compactAction_apply : ∀ k (f : space), (compactAction k f : S∞) = R∞ k f.val
  lieAction_apply : ∀ X (f : space), (lieAction X f : S∞) = π X f.val
  isGKModule : (P).IsGKModule compactAction lieAction
  irreducible : IsIrreducibleGKModule compactAction lieAction
  admissible : IsAdmissibleGKModule compactAction
  unitarizable : (P).IsUnitarizable compactAction lieAction

/-- The cohomology of a spectral summand with coefficients restricted from the real group. -/
abbrev HarrisUnitaryMatsushimaSummand.tensorCohomology
    (S : HarrisUnitaryMatsushimaSummand n I d Δ L π)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G¹ W) (ξ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W) (i : ℕ) :=
  (P).tensorCohomology S.compactAction S.lieAction (ρ.comp (Kc).subtype) ξ i

/-- The cohomology of smooth right translations on a compact quotient is the algebraic
direct sum of the relative cohomologies of its compact-finite spectral summands. -/
def HarrisUnitaryMatsushimaSpectrumStatement : Prop :=
  1 < n →
  ∀ (Δ : Subgroup G¹) (_ : DiscreteTopology Δ) (_ : CompactSpace (LeftQuotient Δ))
    (π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ))
    (_ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π),
    ∃ (L : HarrisUnitaryQuotientL2 n I d Δ) (J : Type)
      (S : J → HarrisUnitaryMatsushimaSummand n I d Δ L π),
      IsHilbertSum ℂ (fun a => ↥(S a).hilbert) (fun a => (S a).hilbert.subtypeₗᵢ) ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
        (ρ : Representation ℂ G¹ W) (ξ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W)
        (_ : IsHarrisUnitaryDifferential ρ ξ) (i : ℕ),
        Nonempty ((P).tensorCohomology (harrisUnitarySmoothCompactAction n I d Δ)
          π (ρ.comp (Kc).subtype) ξ i ≃ₗ[ℂ]
          (⨁ a : J, HarrisUnitaryMatsushimaSummand.tensorCohomology n I d Δ L π (S a) ρ ξ i))

/-- A nonzero algebraic direct sum of relative cohomologies has a nonzero summand. -/
private theorem nontrivial_summand_of_equiv_directSum
    {M : Type} [AddCommGroup M] [Module ℂ M] [Nontrivial M] {J : Type}
    (N : J → Type) [∀ a, AddCommGroup (N a)] [∀ a, Module ℂ (N a)]
    (e : M ≃ₗ[ℂ] (⨁ a : J, N a)) : ∃ a, Nontrivial (N a) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  by_contra! h
  apply hxy
  apply e.injective
  exact DFinsupp.ext fun a => (h a).elim _ _

/-- Nonvanishing of the smooth relative cohomology gives an irreducible, admissible,
unitarizable norm-one module with nonzero cohomology. -/
theorem harrisUnitaryMatsushimaSpectrum_nontrivial
    (h : HarrisUnitaryMatsushimaSpectrumStatement n I d) (hn : 1 < n)
    (hΔ : DiscreteTopology Δ) (hcomp : CompactSpace (LeftQuotient Δ))
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : Representation ℂ G¹ W) (ξ : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hξ : IsHarrisUnitaryDifferential ρ ξ) (i : ℕ)
    [Nontrivial ((P).tensorCohomology R∞ π (ρ.comp (Kc).subtype) ξ i)] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (πK : Representation ℂ Kc V) (πV : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ V),
      (P).IsGKModule πK πV ∧ IsIrreducibleGKModule πK πV ∧ IsAdmissibleGKModule πK ∧
        (P).IsUnitarizable πK πV ∧ Nontrivial ((P).tensorCohomology πK πV (ρ.comp (Kc).subtype) ξ i) := by
  obtain ⟨L, J, S, _, hcoh⟩ := h hn Δ hΔ hcomp π hπ
  obtain ⟨e⟩ := hcoh W ρ ξ hξ i
  obtain ⟨a, ha⟩ := nontrivial_summand_of_equiv_directSum
    (fun a => HarrisUnitaryMatsushimaSummand.tensorCohomology n I d Δ L π (S a) ρ ξ i) e
  exact ⟨(S a).space, inferInstance, inferInstance, (S a).compactAction, (S a).lieAction,
    (S a).isGKModule, (S a).irreducible, (S a).admissible, (S a).unitarizable, ha⟩

end Langlands.Shimura
