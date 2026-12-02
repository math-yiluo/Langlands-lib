import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # The socle and cosocle of the standard module of a segment -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Proposition 7.2, first part, for the Kazhdan–Patterson covers `G s` of
`GL_s(F)` with parameter `c`. Let `Δ = [a, b]_ρ` be a segment of an irreducible quasicuspidal
genuine representation `ρ` of `G r₀`, with `ν_ρ = ν ^ s₀` for the reducibility exponent `s₀` of
`ρ`. Let `τ` and `τ'` be metaplectic tensor products, for a character `ω` of the centre of
`G (deg Δ)`, of `(ρ ν_ρ ^ a, …, ρ ν_ρ ^ b)` and of `(ρ ν_ρ ^ b, …, ρ ν_ρ ^ a)`, and let
`Π(Δ)_ω` and `Π'(Δ)_ω` be their normalized inductions. Then some irreducible `Z` is the unique
irreducible subrepresentation of `Π(Δ)_ω`, occurs in it with multiplicity one, and is the unique
irreducible quotient of `Π'(Δ)_ω`; and some irreducible `L` is the unique irreducible quotient of
`Π(Δ)_ω`, occurs in it with multiplicity one, and is the unique irreducible subrepresentation of
`Π'(Δ)_ω`. -/
def KPSegmentSocleHeadStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Δ : KPSegment.{u, u, u} G D ε),
      (letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible) →
      (letI := (D Δ.rank).topology;
        IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation) →
      IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent →
      ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
          (G Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
        (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
        (τ τ' : letI := (D Δ.degree).topology;
          GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε),
        IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
          Δ.factors ω τ →
        IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
          Δ.factorsDown ω τ' →
        letI := (D Δ.degree).topology;
        let P := (kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj τ
        let P' := (kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj τ'
        (∃ Z : GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε,
          IsIrreducibleSocle P.obj.representation Z.obj.representation ∧
            HasJordanHolderMultiplicity P.obj.obj Z.obj.obj 1 ∧
            IsIrreducibleHead P'.obj.representation Z.obj.representation) ∧
        (∃ L : GenuineSmoothRep.{u, u, u} (inl (G Δ.degree)) ε,
          IsIrreducibleHead P.obj.representation L.obj.representation ∧
            HasJordanHolderMultiplicity P.obj.obj L.obj.obj 1 ∧
            IsIrreducibleSocle P'.obj.representation L.obj.representation)

end Langlands.KazhdanPatterson
