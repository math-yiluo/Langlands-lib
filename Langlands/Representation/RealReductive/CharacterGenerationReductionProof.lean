import Langlands.Representation.RealReductive.CharacterGenerationReductionStatement
import Langlands.Representation.RealReductive.CharacterGeneration.Presentations

/-! # Integral generation by descent in a finite family of standard modules -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.VirtualRepresentation GKModule grothendieckGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace CharacterGeneration

/-- A submodule containing the standard classes at a given character contains all
irreducible classes at that character. -/
theorem irreducible_mem {R : RealReductiveGroup 𝔸 G} (hI : R.IsInnerType)
    (hcomp : GKCompositionClassStatement.{u,v,max v w} R)
    (hbound : LanglandsSubquotientBoundStatement.{u,v,w} R)
    (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) (L : Submodule ℤ (grothendieckGroup.{u,v,max v w} R))
    (hstd : ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
      (ν : P.ComplexDual), IsLanglandsData P σ ν →
      let X := hilbertGKModule R (P.normalizedInduction σ ν)
      ∃ h : X.IsAdmissible ∧ X.HasFiniteLength, (∃ ψ, X.HasInfinitesimalCharacter ψ) ∧
        (X.HasInfinitesimalCharacter ξ → ofObject R ⟨X, h⟩ ∈ L))
    (Y : FiniteLengthHarishChandraModule.{u,v,max v w} R) (hi : Y.val.IsIrreducible)
    (hξ : Y.val.HasInfinitesimalCharacter ξ) : ofObject R Y ∈ L := by
  classical
  by_contra hn
  let B := {Z : FiniteLengthHarishChandraModule.{u,v,max v w} R //
    Z.val.IsIrreducible ∧ Z.val.HasInfinitesimalCharacter ξ ∧ ofObject R Z ∉ L}
  obtain ⟨I, hI', b, hb⟩ := finite_representatives hI (fun z : B => z.val.val)
    (fun z => z.2.1) ξ (fun z => z.2.2.1)
  have : Nonempty I := (hb ⟨Y, hi, hξ, hn⟩).nonempty
  obtain ⟨P₀, h₀⟩ := exists_minimalParabolicPair R
  choose P σ ν a ha using fun i => standard_presentation.{u,v,w} hI P₀ h₀ (b i).val.val
    (b i).2.1 (b i).val.2.1
  obtain ⟨i, hmin⟩ := Finite.exists_min (fun i => traceForm (a i : 𝔸) (a i : 𝔸))
  obtain ⟨hst, hd, hq, ht⟩ := ha i
  obtain ⟨q, hq', hs⟩ := canonical_quotient hq
  obtain ⟨h, ⟨ψ, hψ⟩, hmem⟩ := hstd (P i) (σ i) (ν i) hd
  have he := character_unique (b i).2.1 (character_quotient hψ q hq' hs) (b i).2.2.1
  subst ψ
  apply (b i).2.2.2
  refine quotient_mem hcomp L ⟨_, h⟩ (b i).val (b i).2.1 q hq' hs (hmem hψ) ?_
  intro U hu Z hz p hp hps
  have hzξ := character_quotient (character_submodule hψ U) p hp hps
  by_contra hzn
  obtain ⟨j, e, he⟩ := hb ⟨Z, hz, hzξ, hzn⟩
  obtain ⟨hst', hd', hqj, ht'⟩ := ha j
  apply (hmin j).not_gt
  exact hbound hI P₀ h₀ (P j) (σ j) (ν j) (P i) (σ i) (ν i) (b j).val.val
    hst' hst hd' hd hqj U hu (e.toLinearMap.comp p)
    ⟨fun k x => (congrArg e (hp.1 k x)).trans (he.1 k (p x)),
     fun A x => (congrArg e (hp.2 A x)).trans (he.2 A (p x))⟩
    (e.surjective.comp hps) (a j) (a i) ht' ht

end CharacterGeneration

open CharacterGeneration

/-- Integral descent for a family containing the standard modules. -/
theorem characterGenerationReduction (R : RealReductiveGroup 𝔸 G) :
    CharacterGenerationReductionStatement.{u,v,w} R := by
  intro hcomp hbound hI S hstd
  let F (ξ : R.envelopingCenter →ₐ[ℂ] ℂ) :=
    {Z : FiniteLengthHarishChandraModule.{u,v,max v w} R | S Z ∧ Z.val.HasInfinitesimalCharacter ξ}
  have hex (Y : FiniteLengthHarishChandraModule.{u,v,max v w} R) (hi : Y.val.IsIrreducible) :
      ∃ ξ, Y.val.HasInfinitesimalCharacter ξ ∧ ofObject R Y ∈ Submodule.span ℤ (ofObject R '' F ξ) := by
    obtain ⟨ξ, hξ⟩ := Y.val.irreducibleGKInfinitesimalCharacter hI hi
    refine ⟨ξ, hξ, irreducible_mem hI hcomp hbound ξ _ ?_ Y hi hξ⟩
    intro P σ ν hd X
    obtain ⟨⟨had, hfl⟩, hchar, hS⟩ := hstd P σ ν hd
    exact ⟨⟨had, hfl⟩, hchar, fun hx => Submodule.subset_span ⟨⟨X, had, hfl⟩, ⟨hS, hx⟩, rfl⟩⟩
  constructor
  · apply eq_top_of_irreducibles hcomp
    intro Y hi
    obtain ⟨ξ, _, hmem⟩ := hex Y hi
    exact Submodule.span_mono (Set.image_mono (show F ξ ⊆ {Z | S Z} from fun _ h => h.1)) hmem
  · intro Y hi
    obtain ⟨ξ, hξ, hmem⟩ := hex Y hi
    obtain ⟨n, a, Z, hz, he⟩ := finite_expansion hmem
    exact ⟨ξ, n, a, Z, hξ, hz, he⟩

end Langlands.RealReductive
