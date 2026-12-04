import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.Group.GL.ReverseBlocks
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # An irreducibility criterion for genuine representations of covers of `GL_r` -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Lemma 5.4, for the composition `β = (r)`. Let `τ` be an irreducible
genuine representation of the covered standard Levi of a block shape and `π` a nonzero genuine
representation of finite length of the cover. If `π` is a subrepresentation of the normalized
induction of `τ` along the standard parabolic and a quotient of its normalized induction along
the opposite parabolic, and `τ` occurs with multiplicity one in the Jordan–Hölder series of the
normalized Jacquet module of the standard induction, then `π` is irreducible. -/
def KPIrreducibilityCriterionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (π : KPGenuineSmoothRep.{u, u} σ D.topology ε),
    letI := D.topology
    let I := (kpNormalizedInduction σ D hn ε B).obj τ
    let Ī := (kpOppositeNormalizedInduction σ D hn ε B).obj τ
    τ.obj.IsIrreducible → Nontrivial π.obj → π.obj.HasFiniteLength →
    π.obj.IsSubrepresentation I.obj → π.obj.IsQuotient Ī.obj →
    HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj I).obj.obj τ.obj.obj 1 →
    π.obj.IsIrreducible

/-- Kaplan, Lapid and Zou, Corollary 5.5, for the Kazhdan–Patterson covers `G s` of `GL_s(F)`
with parameter `c`. Let `σ₁, …, σₖ` be irreducible genuine representations of the covers of the
blocks of a block shape `B`, let `τ` be a metaplectic tensor product of `(σ₁, …, σₖ)` and `τ'`
one of `(σₖ, …, σ₁)` on the reversed shape, both for a character `ω` of the centre. Let `π` be a
nonzero genuine representation of finite length of `G r`. If `π` is a subrepresentation of
`(σ₁ × ⋯ × σₖ)_ω`, the normalized induction of `τ`, and a quotient of `(σₖ × ⋯ × σ₁)_ω`, the
normalized induction of `τ'`, and `τ` occurs with multiplicity one in the Jordan–Hölder series
of the normalized Jacquet module of `(σ₁ × ⋯ × σₖ)_ω` along `B`, then `π` is irreducible. -/
def KPProductIrreducibilityCriterionStatement : Prop :=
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
      (σs : ∀ i : Fin B.length,
        KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε),
      (∀ i, letI := (D (B.size i)).topology; (σs i).obj.IsIrreducible) →
      ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
          (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
        (m' : NormalizedTwoCocycle.MapData
          (blockLeviCocycle B.reverse (fun i => K (B.reverse.size i)) H c)
          (G r) (MonoidHom.id (rootsOfUnity n F)) (B.reverse.leviEmbedding F))
        (ω : Subgroup.center (G r).Extension →* ℂˣ)
        (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
        (τ' : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B.reverse),
        IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
          (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB σs ω τ →
        IsGenuineMetaplecticTensorProduct B.reverse n (G r) hn (D r) ε
          (fun i => K (B.reverse.size i)) H c m' hA (fun i => D (B.reverse.size i)) hB
          (fun i => σs i.rev) ω τ' →
        ∀ π : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε,
          letI := (D r).topology
          let P := (kpNormalizedInduction (G r) (D r) hn ε B).obj τ
          let P' := (kpNormalizedInduction (G r) (D r) hn ε B.reverse).obj τ'
          Nontrivial π.obj → π.obj.HasFiniteLength →
          π.obj.IsSubrepresentation P.obj → π.obj.IsQuotient P'.obj →
          HasJordanHolderMultiplicity
            ((kpNormalizedJacquet (G r) (D r) hn ε B).obj P).obj.obj τ.obj.obj 1 →
          π.obj.IsIrreducible

end Langlands.KazhdanPatterson
