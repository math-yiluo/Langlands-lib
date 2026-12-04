import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupport
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # The support criterion for multiplicity one in Jacquet modules of products

Support matrices (`IsKPSupportMatrix`) and the support form of the coordinate geometric lemma
(`KPJacquetInductionSupportCriterionStatement`), an input to Kaplan, Lapid and Zou, Lemma 5.8
(`KPProductMultiplicityOneStatement`). -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section SupportMatrix

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- A support matrix of a block family `π` of a block shape `B`, after the coordinate version of
the geometric lemma (Zelevinsky, §1.6; Mínguez, §2). It is a square matrix `P` of multisets of
weak equivalence classes, indexed by the blocks of `B`, such that:

* for every column `j`, the column sum `∑ i, P i j` is a weak cuspidal support of `π j`;
* for every row `i`, the row sum `∑ j, P i j` is a weak cuspidal support of `π i`;
* for every row `i` and every cut of the columns after the column `j₀`, if the head
  `∑ j ≤ j₀, P i j` and the tail `∑ j > j₀, P i j` have positive total sizes `b` and `t`, then the
  normalized Jacquet module of `π i` along the composition `(b, t)` has a subquotient
  `(σ₁ ⊗ σ₂)_ω` with `σ₁`, `σ₂` irreducible, the head a weak cuspidal support of `σ₁` and the tail
  one of `σ₂`.

The total size of a multiset of classes is the sum of the sizes `s` of its members. -/
def IsKPSupportMatrix {r : ℕ} (B : BlockShape r)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (P : Fin B.length → Fin B.length → Multiset (KPWeakClass hn K H c D ε)) : Prop :=
  (∀ j, IsKPWeakCuspidalSupport hn hA K H c D ε (π j) (∑ i, P i j)) ∧
    (∀ i, IsKPWeakCuspidalSupport hn hA K H c D ε (π i) (∑ j, P i j)) ∧
    ∀ (i j₀ : Fin B.length) (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (h : b + t = B.size i),
      ((∑ j ∈ Finset.univ.filter (· ≤ j₀), P i j).map Sigma.fst).sum = b →
      ((∑ j ∈ Finset.univ.filter (j₀ < ·), P i j).map Sigma.fst).sum = t →
      ∃ (σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε
          (BlockShape.ofPair b t hb ht h))
        (σ₁ : KPGenuineSmoothRep.{u, u} (𝒢 b) (D b).topology ε)
        (σ₂ : KPGenuineSmoothRep.{u, u} (𝒢 t) (D t).topology ε)
        (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (BlockShape.ofPair b t hb ht h)
            (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c)
          (𝒢 (B.size i)) (MonoidHom.id (rootsOfUnity n F))
          ((BlockShape.ofPair b t hb ht h).leviEmbedding F))
        (ω : Subgroup.center (𝒢 (B.size i)).Extension →* ℂˣ),
        (letI := (D b).topology; σ₁.obj.IsIrreducible) ∧
          (letI := (D t).topology; σ₂.obj.IsIrreducible) ∧
          (letI := (D (B.size i)).topology;
            σ.obj.IsSubquotient
              ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε
                (BlockShape.ofPair b t hb ht h)).obj (π i)).obj) ∧
          IsGenuineMetaplecticTensorProduct (BlockShape.ofPair b t hb ht h) n (𝒢 (B.size i)) hn
            (D (B.size i)) ε (fun l => K ((BlockShape.ofPair b t hb ht h).size l)) H c m hA
            (fun l => D ((BlockShape.ofPair b t hb ht h).size l)) Nat.zero_lt_two
            (blockPairFamily
              (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
              hb ht h σ₁ σ₂) ω σ ∧
          IsKPWeakCuspidalSupport hn hA K H c D ε σ₁
            (∑ j ∈ Finset.univ.filter (· ≤ j₀), P i j) ∧
          IsKPWeakCuspidalSupport hn hA K H c D ε σ₂
            (∑ j ∈ Finset.univ.filter (j₀ < ·), P i j)

end SupportMatrix

/-- The support form of the coordinate geometric lemma for the Kazhdan–Patterson covers `G s`
of `KPTwoSegmentProductStatement` (Kaplan, Lapid and Zou, Proposition 5.7 and the coordinate
version after it; Zelevinsky, §1.6; Mínguez, Proposition 2.1). Let `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` be a
metaplectic tensor product of irreducible genuine representations `π i` of the covers of the
blocks of a nonempty block shape `B` of `r`. If every support matrix of `π` (`IsKPSupportMatrix`)
is diagonal, then `τ` occurs with Jordan–Hölder multiplicity one in the normalized Jacquet
module along `B` of the normalized induction `i_B(τ)`, and also in the normalized Jacquet module
along `B` of the normalized induction `ī_B(τ)` along the opposite parabolic. -/
def KPJacquetInductionSupportCriterionStatement : Prop :=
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
        (∀ P : Fin B.length → Fin B.length → Multiset (KPWeakClass hn K H c D ε),
          IsKPSupportMatrix hn hA K H c D ε B π P → ∀ i j, i ≠ j → P i j = 0) →
        letI := (D r).topology
        HasJordanHolderMultiplicity
            ((kpNormalizedJacquet (G r) (D r) hn ε B).obj
              ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ)).obj.obj τ.obj.obj 1 ∧
          HasJordanHolderMultiplicity
            ((kpNormalizedJacquet (G r) (D r) hn ε B).obj
              ((kpOppositeNormalizedInduction (G r) (D r) hn ε B).obj τ)).obj.obj τ.obj.obj 1

end Langlands.KazhdanPatterson
