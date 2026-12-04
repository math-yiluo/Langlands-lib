import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupport
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # Multiplicity one for products of genuine representations of covers of `GL_r` -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Lemma 5.8, for the Kazhdan–Patterson covers `G s` of `GL_s(F)` with
parameter `c`. Let `π₁, …, πₖ` be irreducible genuine representations of the covers of the blocks
of a nonempty block shape `B` of `r`, and let `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` be a metaplectic tensor
product of them for a character `ω` of the centre of `G r`. Assume the tail condition: for every
block `i`, no weak cuspidal support of `πᵢ`, and no weak cuspidal support of the second factor
`σ₂` of an irreducible subquotient `(σ₁ ⊗ σ₂)_{ωᵢ}` of the normalized Jacquet module of `πᵢ` along
a two-block composition, is contained in a sum of weak cuspidal supports of the later factors
`πⱼ`, `j > i` (`KPJacquetTailAvoids`). Then:

* `τ` occurs with Jordan–Hölder multiplicity one in the normalized Jacquet module along `B` of
  the normalized induction `i_B(τ)`;
* `i_B(τ)` has an irreducible subrepresentation, every irreducible subrepresentation of
  `i_B(τ)` is isomorphic to it, and it occurs in `i_B(τ)` with multiplicity one;
* the normalized induction `ī_B(τ)` along the opposite parabolic has an irreducible quotient,
  every irreducible quotient of `ī_B(τ)` is isomorphic to it, and it occurs in `ī_B(τ)` with
  multiplicity one.

The equality `JH(i_B(τ)) = JH(ī_B(τ))` in the last sentence of the lemma is not part of this
statement. -/
def KPProductMultiplicityOneStatement : Prop :=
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
        (ω : Subgroup.center (G r).Extension →* ℂˣ)
        (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B),
        IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
          (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ →
        -- The tail condition: `T j` ranges over the weak cuspidal supports of `π j`, `j > i`.
        (∀ (i : Fin B.length) (T : Fin B.length → Multiset (KPWeakClass hn K H c D ε)),
          (∀ j, i < j → IsKPWeakCuspidalSupport hn hA K H c D ε (π j) (T j)) →
          KPJacquetTailAvoids hn hA K H c D ε (π i)
            (∑ j ∈ Finset.univ.filter (i < ·), T j)) →
        letI := (D r).topology
        let I := (kpNormalizedInduction (G r) (D r) hn ε B).obj τ
        let Ī := (kpOppositeNormalizedInduction (G r) (D r) hn ε B).obj τ
        HasJordanHolderMultiplicity
            ((kpNormalizedJacquet (G r) (D r) hn ε B).obj I).obj.obj τ.obj.obj 1 ∧
          (∃ X : SmoothRep.{0, u, u} ℂ (G r).Extension,
            X.IsIrreducible ∧ X.IsSubrepresentation I.obj ∧
              (∀ Y : SmoothRep.{0, u, u} ℂ (G r).Extension,
                Y.IsIrreducible → Y.IsSubrepresentation I.obj → Nonempty (Y ≅ X)) ∧
              HasJordanHolderMultiplicity I.obj.obj X.obj 1) ∧
          ∃ X : SmoothRep.{0, u, u} ℂ (G r).Extension,
            X.IsIrreducible ∧ X.IsQuotient Ī.obj ∧
              (∀ Y : SmoothRep.{0, u, u} ℂ (G r).Extension,
                Y.IsIrreducible → Y.IsQuotient Ī.obj → Nonempty (Y ≅ X)) ∧
              HasJordanHolderMultiplicity Ī.obj.obj X.obj 1

end Langlands.KazhdanPatterson
