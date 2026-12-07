import Langlands.Covering.KazhdanPatterson.RefinedCoverJacquetRepresentation
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Filtration.RepresentationLength

/-! # Lengths of Jacquet modules of metaplectic tensor products

The length of the normalized relative Jacquet module of a metaplectic tensor product along a
refinement is the product of the lengths of the normalized Jacquet modules of its factors. -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- A length consequence of Kaplan, Lapid and Zou, Proposition 5.1, for the Kazhdan–Patterson
covers `G s` of `GL_s(F)` with parameter `c`. Let `B` be a nonempty block shape of `r`, `S` a
refinement of `B` (a block shape `S i` of every block size of `B`), and let `τ` be a metaplectic
tensor product on the covered Levi of `B`, for a character `ω` of the centre of `G r`, of
irreducible genuine representations `π i` of `G (B.size i)`. Then the length of the normalized
relative Jacquet module of `τ` along the flattening of `S` is the product over the blocks `i`
of the lengths of the normalized Jacquet modules of `π i` along `S i`. Lengths are in `ℕ∞`. -/
def KPMetaplecticTensorJacquetLengthStatement : Prop :=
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
      {r : ℕ} (B : BlockShape r) (hB : 0 < B.length) (S : BlockRefinement B)
      (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (π : ∀ i : Fin B.length, letI := (D (B.size i)).topology
        GenuineSmoothRep.{u, u, u} (inl (G (B.size i))) ε)
      (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (τ : letI := (D r).topology
        GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B (G r)) ε),
      (∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) →
      IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m hA
        (fun i => D (B.size i)) hB π ω τ →
      (letI := (D r).topology;
        repLength ((refinedCoveredFineJacquetFunctor B S (G r) (D r) hn).obj
          τ.obj).representation) =
        ∏ i : Fin B.length, (letI := (D (B.size i)).topology;
          repLength ((kpNormalizedJacquet (G (B.size i)) (D (B.size i)) hn ε (S i)).obj
            (π i)).obj.representation)

end Langlands.KazhdanPatterson
