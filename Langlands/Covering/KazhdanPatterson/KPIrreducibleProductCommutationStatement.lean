import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.Group.GL.ReverseBlocks
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Irreducible products of genuine representations commute -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Proposition 5.2(5), consequence for irreducible products, for the
Kazhdan–Patterson covers `G s` of `GL_s(F)` with parameter `c`. Let `π₁, …, πₖ` be irreducible
genuine representations of the covers of the blocks of a nonempty block shape `B` of `r`, let
`τ` be a metaplectic tensor product of `(π₁, …, πₖ)` on the covered Levi of `B` and `τ'` one of
`(πₖ, …, π₁)` on the covered Levi of the reversed shape, both for a character `ω` of the centre
of `G r`. If the product `(π₁ × ⋯ × πₖ)_ω`, the normalized induction of `τ`, is irreducible,
then it is isomorphic to the product `(πₖ × ⋯ × π₁)_ω`, the normalized induction of `τ'`. -/
def KPIrreducibleProductCommutationStatement : Prop :=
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
      (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
      (π : ∀ i : Fin B.length,
        KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε),
      (∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) →
      ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
          (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
        (m' : NormalizedTwoCocycle.MapData
          (blockLeviCocycle B.reverse (fun i => K (B.reverse.size i)) H c)
          (G r) (MonoidHom.id (rootsOfUnity n F)) (B.reverse.leviEmbedding F))
        (ω : Subgroup.center (G r).Extension →* ℂˣ)
        (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
        (τ' : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B.reverse),
        IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
          (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ →
        IsGenuineMetaplecticTensorProduct B.reverse n (G r) hn (D r) ε
          (fun i => K (B.reverse.size i)) H c m' hA (fun i => D (B.reverse.size i)) hB
          (fun i => π i.rev) ω τ' →
        letI := (D r).topology
        ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ).obj.IsIrreducible →
        Nonempty ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ ≅
          (kpNormalizedInduction (G r) (D r) hn ε B.reverse).obj τ')

end Langlands.KazhdanPatterson
