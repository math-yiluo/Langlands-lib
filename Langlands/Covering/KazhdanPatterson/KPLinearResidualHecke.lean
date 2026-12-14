import Langlands.Covering.KazhdanPatterson.KPLinearMaximalHecke
import Langlands.Covering.KazhdanPatterson.KPLinearResidualLocal
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataStatement
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

open Langlands.Analysis RestrictedTensor
open scoped _root_.InnerProductSpace
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open scoped commutatorElement
set_option Elab.async false

private theorem fixed_of_conjugates {H E : Type} [Group H] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Representation ℂ H E) (hn : ∀ a x, ‖ρ a x‖ = ‖x‖)
    {V : Submodule ℂ E} (hV : IsIrreducibleSubrepresentation ρ V) {x : E} (hx : x ∈ V)
    (hne : x ≠ 0) (a : H) (ha : ∀ g, ρ (g⁻¹ * a * g) x = x) : ∀ y ∈ V, ρ a y = y := by
  let B := boundedAction ρ hn
  let L (g : H) := B (a * g) - B g
  let W := V ⊓ ⨅ g, (L g).ker
  have hw (z : E) : z ∈ W ↔ z ∈ V ∧ ∀ g, ρ (a * g) z = ρ g z := by
    simp only [W, Submodule.mem_inf, Submodule.mem_iInf]
    exact and_congr_right fun _ => forall_congr' fun g => (sub_eq_zero : ρ (a * g) z - ρ g z = 0 ↔ _)
  have hc : IsClosed (W : Set E) := by
    change IsClosed ((V : Set E) ∩ ((⨅ g, (L g).ker : Submodule ℂ E) : Set E))
    rw [Submodule.coe_iInf]
    exact hV.1.inter (isClosed_iInter fun g => (L g).isClosed_ker)
  have hi : ∀ b, ∀ z ∈ W, ρ b z ∈ W := by
    intro b z hz
    obtain ⟨hz, he⟩ := (hw z).mp hz
    refine (hw _).mpr ⟨hV.2.2.1 b _ hz, fun g => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, mul_assoc]
    exact he _
  have hxw : x ∈ W := by
    refine (hw x).mpr ⟨hx, fun g => ?_⟩
    have he := congrArg (ρ g) (ha g)
    rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left] at he
    exact he
  rcases hV.2.2.2 W inf_le_left hc hi with he | he
  · rw [he, Submodule.mem_bot] at hxw
    contradiction
  intro y hy
  rw [← he] at hy
  simpa using ((hw y).mp hy).2 1

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

attribute [local instance] discreteHeckeLocalTopology discreteHeckeLocalTopologicalGroup
  discreteHeckeLocalMeasurable discreteHeckeLocalBorel discreteHeckeLocalHaar

variable (F : Type) [Field F] [NumberField F]
set_option hygiene false in
local notation "G₂" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F)
set_option hygiene false in
local notation "h₂" => isConnectedReductive_generalLinear F (Fin (1+1))
set_option hygiene false in
local notation "ρ" => canonicalL2RightAction F G₂ centralSplitTorusCharacter h₂
set_option hygiene false in
local notation "L₂" => Lp ℂ 2 (canonicalMeasure F G₂)

/-- The first spherical eigenvalue on the given subspace is a unit complex phase
times the number of right translates in the standard operator. -/
def KPHasMaximalFirstHecke (V : Submodule ℂ L₂) (p : FinitePlace F) : Prop :=
  ∃ (χ : SphericalHeckeAlgebra (padicField p) 1 →ₐ[ℂ] ℂ) (c : ℂ),
    HasSphericalHeckeCharacterOn (canonicalL2LocalAction F 1 p) V χ ∧ ‖c‖ = 1 ∧
      χ (standardHeckeElement (padicField p) 1 1) =
        (((padicField p).canonicalTopologicalData.residueCardinality : ℂ) + 1) * c

private theorem exists_fixed {V : Submodule ℂ L₂} {p : FinitePlace F}
    (h : KPHasMaximalFirstHecke F V p) :
    ∃ x ∈ V, x ≠ 0 ∧ ∀ a b : PlaceGroupPoints F G₂ (.inr p),
      ρ (ofPlace F G₂ (.inr p) ⁅a,b⁆) x = x := by
  obtain ⟨χ, c, ⟨⟨x, hx, hne⟩, he⟩, hc, hχ⟩ := h
  let σ := canonicalL2LocalAction F 1 p
  have hn : ∀ g y, ‖smoothPart σ g y‖ = ‖y‖ := fun g y =>
    norm_canonicalL2RightAction h₂
      (ofPlace F G₂ (.inr p) ((localGLEquiv F (1+1) (.inr p)).symm g)) y.val
  have h₁ := he (standardHeckeElement (padicField p) 1 1) x hx
  rw [hχ] at h₁
  have hl := kpLineStabilizer_of_maximalHecke (padicField p) (smoothPart σ)
    (isSmooth_smoothPart σ) hn x hne hc h₁ (he (standardHeckeElement (padicField p) 1 2) x hx)
  refine ⟨x.val.val, hx, fun hz => hne (Subtype.ext (Subtype.ext hz)), fun a b => ?_⟩
  let e := localGLEquiv F (1+1) (.inr p)
  have hf := kpLineStabilizer_commutator (smoothPart σ) x.val (e a) (e b) (hl _) (hl _)
  have hh := congrArg Subtype.val hf
  change ρ (ofPlace F G₂ (.inr p) (e.symm ⁅e a,e b⁆)) x.val.val = x.val.val at hh
  rwa [← map_commutatorElement, MulEquiv.symm_apply_apply] at hh

/-- A maximal first eigenvalue at one place forces all commutators there to fix the
entire irreducible summand, even when the spherical vector depends on the place. -/
theorem KPHasMaximalFirstHecke.trivial {V : Submodule ℂ L₂} {p : FinitePlace F}
    (h : KPHasMaximalFirstHecke F V p) (hV : IsIrreducibleSubrepresentation ρ V)
    (a b : PlaceGroupPoints F G₂ (.inr p)) :
    ∀ x ∈ V, ρ (ofPlace F G₂ (.inr p) ⁅a,b⁆) x = x := by
  obtain ⟨x, hx, hne, hf⟩ := exists_fixed F h
  apply fixed_of_conjugates ρ (norm_canonicalL2RightAction h₂) hV hx hne
  intro g
  let y := atPlace F G₂ (.inr p) g
  refine (congrArg (fun z => ρ z x) ?_).trans (hf (y⁻¹ * a * y) (y⁻¹ * b * y))
  apply ext_atPlace F G₂
  intro j
  by_cases hj : j = .inr p
  · subst j
    rw [map_mul, map_mul, map_inv, atPlace_ofPlace_same, atPlace_ofPlace_same]
    change y⁻¹ * ⁅a,b⁆ * y = _
    simp only [commutatorElement_def, mul_inv_rev, inv_inv]
    group
  · rw [map_mul, map_mul, map_inv, atPlace_ofPlace_of_ne F G₂ _ j hj,
      atPlace_ofPlace_of_ne F G₂ _ j hj, mul_one, inv_mul_cancel]

/-- The exceptional set need contain only the archimedean places and the finite
exceptions to the maximal-eigenvalue condition. -/
theorem kpLocalCommutatorsTrivial_of_maximal {V : Submodule ℂ L₂}
    (hV : IsIrreducibleSubrepresentation ρ V) (s : Finset (FinitePlace F))
    (h : ∀ p, p ∉ s → KPHasMaximalFirstHecke F V p) :
    KPLocalCommutatorsTrivial F (1+1) h₂ V := by
  refine ⟨(Finset.univ : Finset (InfinitePlace F)).disjSum s, ?_⟩
  rintro (v | p) hi
  · simp at hi
  · exact (h p (by simpa using hi)).trivial F hV

end Langlands.KazhdanPatterson
