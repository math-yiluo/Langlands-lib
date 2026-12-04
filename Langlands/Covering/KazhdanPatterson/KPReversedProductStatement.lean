import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.Group.GL.ReverseBlocks
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Aubert.General.Parabolic

/-! # Products in the reversed order and induction from the opposite parabolic -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Aubert.General (conjugationFunctor)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Proposition 5.2(3), second isomorphism, for a cover of `GL_r` by
the `n`-th roots of unity given by any central cocycle with a local splitting topology. Let `g`
lift the block reversal matrix of a block shape `B`, so that conjugation by `g` carries the
covered Levi of the reversed shape to the covered Levi of `B`. If a genuine representation `A`
of the covered Levi of `B` is isomorphic to the conjugate `x ↦ A'(g⁻¹ x g)` of a genuine
representation `A'` of the covered Levi of the reversed shape, then the normalized induction of
`A'` along the standard parabolic of the reversed shape is isomorphic to the normalized
induction of `A` along the parabolic opposite to the standard parabolic of `B`. -/
def KPOppositeInductionReversalStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (g : σ.Extension), projection σ g = B.reverseMatrix F →
    letI := D.topology
    ∀ (hgM : ∀ x : σ.Extension, x ∈ (kpOppositeParabolicTriple σ D hn B).M ↔
        g⁻¹ * x * g ∈ (kpParabolicTriple σ D hn B.reverse).M)
      (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
      (A' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B.reverse),
      Nonempty (A.obj ≅ (conjugationFunctor g hgM).obj A'.obj) →
      Nonempty ((kpNormalizedInduction σ D hn ε B.reverse).obj A' ≅
        (kpOppositeNormalizedInduction σ D hn ε B).obj A)

/-- Kaplan, Lapid and Zou, Proposition 5.2(3), for the Kazhdan–Patterson covers `G s` of
`GL_s(F)` with parameter `c`. Let `π₁, …, πₖ` be irreducible genuine representations of the
covers of the blocks of a block shape `B` of `r`, let `τ` be a metaplectic tensor product of
`(π₁, …, πₖ)` on the covered Levi of `B` and `τ'` one of `(πₖ, …, π₁)` on the covered Levi of
the reversed shape, both for a character `ω` of the centre of `G r`. Then:

* (Proposition 4.13 for the longest Weyl element) for every lift `g` of the block reversal
  matrix of `B`, the representation `τ` is isomorphic to the conjugate `x ↦ τ'(g⁻¹ x g)`;
* the product `(πₖ × ⋯ × π₁)_ω`, the normalized induction of `τ'` along the standard parabolic
  of the reversed shape, is isomorphic to the normalized induction of `τ` along the parabolic
  opposite to the standard parabolic of `B`. -/
def KPReversedProductStatement : Prop :=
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
        (∀ g : (G r).Extension, projection (G r) g = B.reverseMatrix F →
          ∀ hgM : ∀ x : (G r).Extension, x ∈ (kpOppositeParabolicTriple (G r) (D r) hn B).M ↔
              g⁻¹ * x * g ∈ (kpParabolicTriple (G r) (D r) hn B.reverse).M,
            Nonempty (τ.obj ≅ (conjugationFunctor g hgM).obj τ'.obj)) ∧
        Nonempty ((kpNormalizedInduction (G r) (D r) hn ε B.reverse).obj τ' ≅
          (kpOppositeNormalizedInduction (G r) (D r) hn ε B).obj τ)

end Langlands.KazhdanPatterson
