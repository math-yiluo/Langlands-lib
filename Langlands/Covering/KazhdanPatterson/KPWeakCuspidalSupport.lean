import Langlands.Covering.KazhdanPatterson.GenuineCuspidalSupport
import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Representation.Category.Subquotients

/-! # Weak cuspidal support of genuine representations of covers of `GL`

The weak cuspidal support of Kaplan, Lapid and Zou, §5.4, for a family of covers
`(K s).pointwiseMul (determinantTwist H c)` of the groups `GL_s(F)`: the multiset of weak
equivalence classes of the factors `ρ₁, …, ρₖ` of a cuspidal pair `(G_β, (ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω)` whose
normalized induction contains the representation. The predicate `IsKPWeakCuspidalSupport` says
that a given multiset arises in this way from some cuspidal pair; the tail condition of
Kaplan, Lapid and Zou, Lemma 5.8, is `KPJacquetTailAvoids`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- A weak equivalence class of irreducible genuine representations of one of the covers
`(K s).pointwiseMul (determinantTwist H c)`, tagged by the size `s`: the disjoint union over `s`
of the sets `Irr_{ε,∼}` of Kaplan, Lapid and Zou, Definition 4.2. Multisets of these are the
weak cuspidal supports. -/
def KPWeakClass : Type (u + 1) :=
  Σ s : ℕ, letI := (D s).topology
    KPIrrTwistClass.{u, u, u, u} (inl (𝒢 s)) (projection (𝒢 s)) (D s).continuous_projection
      (projection_inl (𝒢 s)) n hn ε

/-- The weak equivalence class `[π]` of an irreducible genuine representation `π` of the cover of
`GL_s(F)`, tagged by `s`. -/
def kpWeakClassOf {s : ℕ}
    (π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (hπ : letI := (D s).topology; π.obj.IsIrreducible) : KPWeakClass hn K H c D ε :=
  ⟨s, Quotient.mk _ ⟨π, hπ⟩⟩

/-- `S` is a weak cuspidal support of `π` (Kaplan, Lapid and Zou, §5.4): there are a block shape
`C` of `s`, irreducible genuine representations `ρ₁, …, ρₖ` of the covers of the blocks of `C`,
and an irreducible quasicuspidal genuine representation `ρ = (ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω` of the covered
standard Levi of `C`, a metaplectic tensor product of the `ρᵢ` for a character `ω` of the centre,
such that `π` embeds into the normalized induction of `ρ` and `S` is the multiset
`[ρ₁] + ⋯ + [ρₖ]` of weak equivalence classes. -/
def IsKPWeakCuspidalSupport {s : ℕ}
    (π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (S : Multiset (KPWeakClass hn K H c D ε)) : Prop :=
  letI : TopologicalSpace (𝒢 s).Extension := (D s).topology
  ∃ (C : BlockShape s) (hC : 0 < C.length)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => K (C.size i)) H c)
      (𝒢 s) (MonoidHom.id (rootsOfUnity n F)) (C.leviEmbedding F))
    (ω : Subgroup.center (𝒢 s).Extension →* ℂˣ)
    (ρs : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (C.size i)) (D (C.size i)).topology ε)
    (hρs : ∀ i, letI := (D (C.size i)).topology; (ρs i).obj.IsIrreducible)
    (ρ : KPGenuineLeviSmoothRep.{u, u} (𝒢 s) (D s).topology ε C),
    IsGenuineMetaplecticTensorProduct C n (𝒢 s) hn (D s) ε (fun i => K (C.size i)) H c m hA
        (fun i => D (C.size i)) hC ρs ω ρ ∧
      IsKPLeviQuasicuspidal (𝒢 s) (D s) hn C ρ.obj.representation ∧
      π.obj.IsSubrepresentation ((kpNormalizedInduction (𝒢 s) (D s) hn ε C).obj ρ).obj ∧
      S = Multiset.map (fun i => kpWeakClassOf hn K H c D ε (ρs i) (hρs i)) Finset.univ.val

/-- The tail condition of Kaplan, Lapid and Zou, Lemma 5.8, for one representation `π` of the
cover of `GL_s(F)` against a multiset `T` of weak equivalence classes (in the lemma, the sum of
the weak cuspidal supports of the later factors):

* no weak cuspidal support of `π` is contained in `T` (the one-block composition `(s)`);
* for every composition `(b, t)` of `s` with two positive parts and every subquotient `σ` of the
  normalized Jacquet module of `π` along `(b, t)` that is a metaplectic tensor product
  `(σ₁ ⊗ σ₂)_ω` of irreducible representations `σ₁` and `σ₂`, no weak cuspidal support of `σ₂`
  is contained in `T`. -/
def KPJacquetTailAvoids {s : ℕ}
    (π : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (T : Multiset (KPWeakClass hn K H c D ε)) : Prop :=
  (∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε π S → ¬ S ≤ T) ∧
    ∀ (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (h : b + t = s)
      (σ : KPGenuineLeviSmoothRep.{u, u} (𝒢 s) (D s).topology ε
        (BlockShape.ofPair b t hb ht h)),
      (letI := (D s).topology;
        σ.obj.IsSubquotient
          ((kpNormalizedJacquet (𝒢 s) (D s) hn ε (BlockShape.ofPair b t hb ht h)).obj π).obj) →
      ∀ (σ₁ : KPGenuineSmoothRep.{u, u} (𝒢 b) (D b).topology ε)
        (σ₂ : KPGenuineSmoothRep.{u, u} (𝒢 t) (D t).topology ε),
        (letI := (D b).topology; σ₁.obj.IsIrreducible) →
        (letI := (D t).topology; σ₂.obj.IsIrreducible) →
        ∀ (m : NormalizedTwoCocycle.MapData
            (blockLeviCocycle (BlockShape.ofPair b t hb ht h)
              (fun i => K ((BlockShape.ofPair b t hb ht h).size i)) H c)
            (𝒢 s) (MonoidHom.id (rootsOfUnity n F))
            ((BlockShape.ofPair b t hb ht h).leviEmbedding F))
          (ω : Subgroup.center (𝒢 s).Extension →* ℂˣ),
          IsGenuineMetaplecticTensorProduct (BlockShape.ofPair b t hb ht h) n (𝒢 s) hn (D s) ε
              (fun i => K ((BlockShape.ofPair b t hb ht h).size i)) H c m hA
              (fun i => D ((BlockShape.ofPair b t hb ht h).size i)) Nat.zero_lt_two
              (blockPairFamily
                (T := fun k => KPGenuineSmoothRep.{u, u} (𝒢 k) (D k).topology ε)
                hb ht h σ₁ σ₂) ω σ →
            ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε σ₂ S → ¬ S ≤ T

end Langlands.KazhdanPatterson
