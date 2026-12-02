import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Representation.Classification.ConstituentRelations

/-! # The representations `Z(Δ)_ω` and `L(Δ)_ω` of a segment, as predicates

For a segment `Δ = [a, b]_ρ` of genuine representations of covers of general linear groups and a
character `ω` of the centre of the cover of `GL_{deg Δ}(F)`, Kaplan, Lapid and Zou
(Proposition 7.2) write `Z(Δ)_ω` for the socle and `L(Δ)_ω` for the cosocle of the product
`Π(Δ)_ω = (ρ ν_ρ ^ a × ⋯ × ρ ν_ρ ^ b)_ω`. This module defines the predicates saying that a genuine
smooth representation is the unique irreducible subrepresentation, respectively the unique
irreducible quotient, of the normalized induction of some metaplectic tensor product of
`(ρ ν_ρ ^ a, …, ρ ν_ρ ^ b)` for `ω`. -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s : ℕ, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- `Z` is a representation `Z(Δ)_ω` of Kaplan, Lapid and Zou, Proposition 7.2, for the covers
`(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`: for some map of extensions `m` and some
metaplectic tensor product `τ` of `(ρ ν_ρ ^ a, …, ρ ν_ρ ^ b)` for `ω` on the covered Levi of
`Δ.shape`, `Z` is irreducible and embeds in the normalized induction of `τ`, and every irreducible
subrepresentation of that induction is the image of `Z`. -/
def IsKPSegmentSocle
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Z : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε) :
    Prop :=
  ∃ (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (Δ.shape.leviEmbedding F))
    (τ : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion Δ.shape
          ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
    IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
        Δ.factors ω τ ∧
      (letI := (D Δ.degree).topology;
        IsIrreducibleSocle
          ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
            hn ε Δ.shape).obj τ).obj.representation
          Z.obj.representation)

/-- `L` is a representation `L(Δ)_ω` of Kaplan, Lapid and Zou, Proposition 7.2, for the covers
`(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`: for some map of extensions `m` and some
metaplectic tensor product `τ` of `(ρ ν_ρ ^ a, …, ρ ν_ρ ^ b)` for `ω` on the covered Levi of
`Δ.shape`, `L` is irreducible and is a quotient of the normalized induction of `τ`, and every
irreducible quotient of that induction has the same kernel. -/
def IsKPSegmentHead
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (L : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε) :
    Prop :=
  ∃ (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (Δ.shape.leviEmbedding F))
    (τ : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion Δ.shape
          ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
    IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
        Δ.factors ω τ ∧
      (letI := (D Δ.degree).topology;
        IsIrreducibleHead
          ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
            hn ε Δ.shape).obj τ).obj.representation
          L.obj.representation)

end Langlands.KazhdanPatterson
