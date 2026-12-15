import Langlands.Representation.RealReductive.CharacterGeneration.Integral
import Langlands.Representation.RealReductive.InfinitesimalCharacterFinitenessProof
import Langlands.Representation.RealReductive.LanglandsClassification.CompactConjugateLanglandsData
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleGKInfinitesimalCharacter
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientConjugation
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientExhaustiveProof
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicStandardization
import Langlands.Representation.RealReductive.LanglandsSubquotientBoundStatement

/-! # Finite families of standard presentations -/

set_option autoImplicit false

namespace Langlands.RealReductive.CharacterGeneration

open Langlands.Archimedean GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A family of irreducibles with common infinitesimal character has a finite
subfamily meeting every isomorphism class represented in it. -/
theorem finite_representatives (hI : R.IsInnerType) {B : Type*}
    (Y : B → GKModule.{u,v,w} R) (hi : ∀ b, (Y b).IsIrreducible)
    (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) (hξ : ∀ b, (Y b).HasInfinitesimalCharacter ξ) :
    ∃ (I : Type) (_ : Finite I) (b : I → B), ∀ z, ∃ i, (Y z).IsEquivalent (Y (b i)) := by
  obtain ⟨m, V, add, mod, ρ, dπ, hV, hcover⟩ :=
    infinitesimalCharacterFiniteness.{u,v,w} 𝔸 G R hI ξ
  let Z : Fin m → GKModule.{u,v,w} R := fun i =>
    @GKModule.mk _ _ _ _ _ _ _ _ _ _ R (V i) (add i) (mod i) (ρ i) (dπ i) (hV i).1
  have h (b : B) : ∃ i, (Y b).IsEquivalent (Z i) := by
    obtain ⟨i, e, he⟩ := hcover _ _ _ (Y b).compatible (hi b) (hξ b)
    exact ⟨i, e, he⟩
  choose f hf using h
  let b : Set.range f → B := fun i => i.property.choose
  refine ⟨Set.range f, inferInstance, b, fun z => ⟨⟨f z, z, rfl⟩, ?_⟩⟩
  let i : Set.range f := ⟨f z, z, rfl⟩
  have he : f (b i) = f z := i.property.choose_spec
  exact (hf z).trans (show (Y (b i)).IsEquivalent (Z (f z)) from he ▸ hf (b i)).symm

/-- Standardize the inducing data and choose the trace dual of the real parameter. -/
theorem standard_presentation (hI : R.IsInnerType) (P₀ : ParabolicPair R) (h₀ : P₀.IsMinimal)
    (Y : GKModule.{u,v,max v w} R) (hi : Y.IsIrreducible) (had : Y.IsAdmissible) :
    ∃ (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
      (ν : P.ComplexDual) (a : P.splitPart), P.IsStandardIn P₀ ∧ IsLanglandsData P σ ν ∧
      IsLanglandsQuotient P σ ν Y ∧ ∀ H : P.splitPart, traceForm (a : 𝔸) (H : 𝔸) = (ν H).re := by
  obtain ⟨P, σ, ν, hd, hq⟩ := langlandsQuotientExhaustive.{u,v,w} R hI Y hi had
  obtain ⟨k, hk⟩ := parabolicStandardizationFromDecomposition langlandsDecomposition hI P P₀ h₀
  obtain ⟨τ, η, ht, hc⟩ := compactConjugateLanglandsData P k σ ν hd
  obtain ⟨a, ha, _⟩ := ParabolicPair.positiveLanglandsParameterTraceDual _ η ht.2
  exact ⟨_, τ, η, a, hk, ht, (langlandsQuotientConjugation P σ ν _ τ η Y hc).mp hq, ha⟩

/-- A Langlands quotient is a quotient of the canonical Harish-Chandra module. -/
theorem canonical_quotient {P : ParabolicPair R}
    {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    {Y : GKModule.{u,v,max v w} R} (hq : IsLanglandsQuotient P σ ν Y) :
    let X := hilbertGKModule R (P.normalizedInduction σ ν)
    ∃ q : X.Space →ₗ[ℂ] Y.Space, X.IsIntertwiner Y q ∧ Function.Surjective q := by
  obtain ⟨ρ, dπ, h, p, hp, hs⟩ := hq.2
  let π := (P.normalizedInduction σ ν).toFrechet
  obtain ⟨e, he⟩ := isEquivalent_harishChandraModule (π := π) (τ := π)
    (ContinuousLinearEquiv.refl ℂ π.Space) (fun _ _ => rfl)
    (isHarishChandraModuleOf_harishChandra R π) h
  exact ⟨p.comp e.toLinearMap,
    ⟨fun k x => (congrArg p (he.1 k x)).trans (hp.1 k (e x)),
     fun Z x => (congrArg p (he.2 Z x)).trans (hp.2 Z (e x))⟩, hs.comp e.surjective⟩

end Langlands.RealReductive.CharacterGeneration
