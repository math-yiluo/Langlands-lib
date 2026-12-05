import Langlands.Covering.KazhdanPatterson.KPProductAssociativityStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.KPInductionSocleTransfer
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitRefinement
import Langlands.Representation.Classification.SegmentHeadSupportGeneric

/-! # Embeddings of segment representations in products of subsegment representations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

section Associativity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The conclusion of `KPProductAssociativityStatement` for one family of cocycles `K s` and
one choice of splitting data `D` and faithful character `ε`. -/
def KPProductAssociativityFor : Prop :=
  ∀ (r : ℕ) (C : BlockShape r) (hC : 0 < C.length)
    (S : Geometric.BlockRefinement C) (hS : ∀ i, 0 < (S i).length)
    (φ : ∀ (i : Fin C.length) (l : Fin (S i).length),
      KPGenuineSmoothRep.{u, u} ((K ((S i).size l)).pointwiseMul (determinantTwist H c))
        (D ((S i).size l)).topology ε),
    (∀ i l, letI := (D ((S i).size l)).topology; (φ i l).obj.IsIrreducible) →
    ∀ (X : ∀ i : Fin C.length,
        KPGenuineSmoothRep.{u, u} ((K (C.size i)).pointwiseMul (determinantTwist H c))
          (D (C.size i)).topology ε),
    (∀ i, letI := (D (C.size i)).topology; (X i).obj.IsIrreducible) →
    ∀ (mS : ∀ i, NormalizedTwoCocycle.MapData
          (blockLeviCocycle (S i) (fun l => K ((S i).size l)) H c)
          ((K (C.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
          ((S i).leviEmbedding F))
      (ωS : ∀ i, Subgroup.center ((K (C.size i)).pointwiseMul
          (determinantTwist H c)).Extension →* ℂˣ)
      (τS : ∀ i,
        KPGenuineLeviSmoothRep.{u, u} ((K (C.size i)).pointwiseMul (determinantTwist H c))
          (D (C.size i)).topology ε (S i)),
    (∀ i, IsGenuineMetaplecticTensorProduct (S i) n
        ((K (C.size i)).pointwiseMul (determinantTwist H c)) hn (D (C.size i)) ε
        (fun l => K ((S i).size l)) H c (mS i) hA (fun l => D ((S i).size l)) (hS i)
        (φ i) (ωS i) (τS i)) →
    ∀ (mC : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => K (C.size i)) H c)
        ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (C.leviEmbedding F))
      (hB : 0 < (C.flatten S).length)
      (mB : NormalizedTwoCocycle.MapData
        (blockLeviCocycle (C.flatten S) (fun k => K ((C.flatten S).size k)) H c)
        ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        ((C.flatten S).leviEmbedding F))
      (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (τC : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
        (D r).topology ε C)
      (τB : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
        (D r).topology ε (C.flatten S)),
      IsGenuineMetaplecticTensorProduct C n ((K r).pointwiseMul (determinantTwist H c)) hn
        (D r) ε (fun i => K (C.size i)) H c mC hA (fun i => D (C.size i)) hC X ω τC →
      IsGenuineMetaplecticTensorProduct (C.flatten S) n
        ((K r).pointwiseMul (determinantTwist H c)) hn (D r) ε
        (fun k => K ((C.flatten S).size k)) H c mB hA (fun k => D ((C.flatten S).size k)) hB
        (fun k => φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) ω τB →
      let IS := fun i =>
        (kpNormalizedInduction ((K (C.size i)).pointwiseMul (determinantTwist H c))
          (D (C.size i)) hn ε (S i)).obj (τS i)
      let IC := (kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
        C).obj τC
      let IB := (kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
        (C.flatten S)).obj τB
      ((∀ i, letI := (D (C.size i)).topology; (X i).obj.IsSubrepresentation (IS i).obj) →
        letI := (D r).topology; IC.obj.IsSubrepresentation IB.obj) ∧
      ((∀ i, letI := (D (C.size i)).topology; (X i).obj.IsQuotient (IS i).obj) →
        letI := (D r).topology; IC.obj.IsQuotient IB.obj) ∧
      ((∀ i, Nonempty (X i ≅ IS i)) → Nonempty (IC ≅ IB))

end Associativity

section PairFamily

universe uR uL

/-- A predicate on (degree, shape, representation, Levi representation) holds along the two
blocks of an ordered pair shape `(a, b)` once it holds for the components over `a` and over `b`.
The predicate is a variable, so the two components are compared argument by argument. -/
theorem blockPairFamily_forall {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    {R : ℕ → Sort uR} {L : ∀ s, BlockShape s → Sort uL}
    (Q : ∀ s (B : BlockShape s), R s → L s B → Prop) (Sa : BlockShape a) (Sb : BlockShape b)
    (XA : R a) (XB : R b) (τA : L a Sa) (τB : L b Sb) (hA : Q a Sa XA τA)
    (hB : Q b Sb XB τB) :
    ∀ i, Q ((BlockShape.ofPair a b ha hb h).size i)
      (blockPairFamily (T := BlockShape) ha hb h Sa Sb i)
      (blockPairFamily (T := R) ha hb h XA XB i)
      (Fin.cons (α := fun i => L ((BlockShape.ofPair a b ha hb h).size i)
          (blockPairFamily (T := BlockShape) ha hb h Sa Sb i))
        τA (Fin.cons τB finZeroElim) i) := by
  intro i
  fin_cases i
  exacts [hA, hB]

end PairFamily

section Embedding

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The subrepresentation and quotient clauses of `KPProductAssociativityFor` for an ordered
two-block shape `(a, b)` refined by shapes `Sa` of `a` and `Sb` of `b`, with the families over
the two blocks given componentwise. -/
theorem KPProductAssociativityFor.pair (hAs : KPProductAssociativityFor hn hA K H c D ε)
    {r a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = r) (Sa : BlockShape a)
    (Sb : BlockShape b)
    (hS : ∀ i, 0 < (blockPairFamily (T := BlockShape) ha hb hab Sa Sb i).length)
    (φ : ∀ (i : Fin (BlockShape.ofPair a b ha hb hab).length)
      (l : Fin (blockPairFamily (T := BlockShape) ha hb hab Sa Sb i).length),
      KPGenuineSmoothRep.{u, u}
        ((K ((blockPairFamily (T := BlockShape) ha hb hab Sa Sb i).size l)).pointwiseMul
          (determinantTwist H c))
        (D ((blockPairFamily (T := BlockShape) ha hb hab Sa Sb i).size l)).topology ε)
    (hφ : ∀ i l,
      letI := (D ((blockPairFamily (T := BlockShape) ha hb hab Sa Sb i).size l)).topology
      (φ i l).obj.IsIrreducible)
    (XA : KPGenuineSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c)) (D a).topology ε)
    (XB : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c)) (D b).topology ε)
    (hXA : letI := (D a).topology; XA.obj.IsIrreducible)
    (hXB : letI := (D b).topology; XB.obj.IsIrreducible)
    (mA : NormalizedTwoCocycle.MapData (blockLeviCocycle Sa (fun l => K (Sa.size l)) H c)
      ((K a).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (Sa.leviEmbedding F))
    (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle Sb (fun l => K (Sb.size l)) H c)
      ((K b).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (Sb.leviEmbedding F))
    (ωA : Subgroup.center ((K a).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (ωB : Subgroup.center ((K b).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (τA : KPGenuineLeviSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c))
      (D a).topology ε Sa)
    (τB : KPGenuineLeviSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c))
      (D b).topology ε Sb)
    (hτA : IsGenuineMetaplecticTensorProduct Sa n ((K a).pointwiseMul (determinantTwist H c)) hn
      (D a) ε (fun l => K (Sa.size l)) H c mA hA (fun l => D (Sa.size l))
      (hS ⟨0, Nat.zero_lt_two⟩) (φ ⟨0, Nat.zero_lt_two⟩) ωA τA)
    (hτB : IsGenuineMetaplecticTensorProduct Sb n ((K b).pointwiseMul (determinantTwist H c)) hn
      (D b) ε (fun l => K (Sb.size l)) H c mB hA (fun l => D (Sb.size l))
      (hS ⟨1, Nat.one_lt_two⟩) (φ ⟨1, Nat.one_lt_two⟩) ωB τB)
    (mC : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair a b ha hb hab)
        (fun i => K ((BlockShape.ofPair a b ha hb hab).size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair a b ha hb hab).leviEmbedding F))
    (hF : 0 < ((BlockShape.ofPair a b ha hb hab).flatten
      (blockPairFamily (T := BlockShape) ha hb hab Sa Sb)).length)
    (mF : NormalizedTwoCocycle.MapData
      (blockLeviCocycle ((BlockShape.ofPair a b ha hb hab).flatten
          (blockPairFamily (T := BlockShape) ha hb hab Sa Sb))
        (fun k => K (((BlockShape.ofPair a b ha hb hab).flatten
          (blockPairFamily (T := BlockShape) ha hb hab Sa Sb)).size k)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (((BlockShape.ofPair a b ha hb hab).flatten
        (blockPairFamily (T := BlockShape) ha hb hab Sa Sb)).leviEmbedding F))
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (τC : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε (BlockShape.ofPair a b ha hb hab))
    (τF : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε ((BlockShape.ofPair a b ha hb hab).flatten
        (blockPairFamily (T := BlockShape) ha hb hab Sa Sb)))
    (hτC : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair a b ha hb hab) n
      ((K r).pointwiseMul (determinantTwist H c)) hn (D r) ε
      (fun i => K ((BlockShape.ofPair a b ha hb hab).size i)) H c mC hA
      (fun i => D ((BlockShape.ofPair a b ha hb hab).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hab XA XB) ω τC)
    (hτF : IsGenuineMetaplecticTensorProduct ((BlockShape.ofPair a b ha hb hab).flatten
        (blockPairFamily (T := BlockShape) ha hb hab Sa Sb)) n
      ((K r).pointwiseMul (determinantTwist H c)) hn (D r) ε
      (fun k => K (((BlockShape.ofPair a b ha hb hab).flatten
        (blockPairFamily (T := BlockShape) ha hb hab Sa Sb)).size k)) H c mF hA
      (fun k => D (((BlockShape.ofPair a b ha hb hab).flatten
        (blockPairFamily (T := BlockShape) ha hb hab Sa Sb)).size k)) hF
      (fun k => φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) ω τF) :
    ((letI := (D a).topology; XA.obj.IsSubrepresentation
        ((kpNormalizedInduction ((K a).pointwiseMul (determinantTwist H c)) (D a) hn ε
          Sa).obj τA).obj) →
      (letI := (D b).topology; XB.obj.IsSubrepresentation
        ((kpNormalizedInduction ((K b).pointwiseMul (determinantTwist H c)) (D b) hn ε
          Sb).obj τB).obj) →
      letI := (D r).topology
      ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
        (BlockShape.ofPair a b ha hb hab)).obj τC).obj.IsSubrepresentation
        ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
          ((BlockShape.ofPair a b ha hb hab).flatten
            (blockPairFamily (T := BlockShape) ha hb hab Sa Sb))).obj τF).obj) ∧
    ((letI := (D a).topology; XA.obj.IsQuotient
        ((kpNormalizedInduction ((K a).pointwiseMul (determinantTwist H c)) (D a) hn ε
          Sa).obj τA).obj) →
      (letI := (D b).topology; XB.obj.IsQuotient
        ((kpNormalizedInduction ((K b).pointwiseMul (determinantTwist H c)) (D b) hn ε
          Sb).obj τB).obj) →
      letI := (D r).topology
      ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
        (BlockShape.ofPair a b ha hb hab)).obj τC).obj.IsQuotient
        ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
          ((BlockShape.ofPair a b ha hb hab).flatten
            (blockPairFamily (T := BlockShape) ha hb hab Sa Sb))).obj τF).obj) := by
  have h := hAs r (BlockShape.ofPair a b ha hb hab) Nat.zero_lt_two
    (blockPairFamily (T := BlockShape) ha hb hab Sa Sb) hS φ hφ
    (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
      ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hab XA XB)
    (by intro i; fin_cases i; exacts [hXA, hXB])
    (Fin.cons (α := fun i => NormalizedTwoCocycle.MapData
        (blockLeviCocycle (blockPairFamily (T := BlockShape) ha hb hab Sa Sb i)
          (fun l => K ((blockPairFamily (T := BlockShape) ha hb hab Sa Sb i).size l)) H c)
        ((K ((BlockShape.ofPair a b ha hb hab).size i)).pointwiseMul (determinantTwist H c))
        (MonoidHom.id (rootsOfUnity n F))
        ((blockPairFamily (T := BlockShape) ha hb hab Sa Sb i).leviEmbedding F))
      mA (Fin.cons mB finZeroElim))
    (Fin.cons (α := fun i => Subgroup.center
        ((K ((BlockShape.ofPair a b ha hb hab).size i)).pointwiseMul
          (determinantTwist H c)).Extension →* ℂˣ)
      ωA (Fin.cons ωB finZeroElim))
    (Fin.cons (α := fun i => KPGenuineLeviSmoothRep.{u, u}
        ((K ((BlockShape.ofPair a b ha hb hab).size i)).pointwiseMul (determinantTwist H c))
        (D ((BlockShape.ofPair a b ha hb hab).size i)).topology ε
        (blockPairFamily (T := BlockShape) ha hb hab Sa Sb i))
      τA (Fin.cons τB finZeroElim))
    (by intro i; fin_cases i; exacts [hτA, hτB]) mC hF mF ω τC τF hτC hτF
  exact ⟨fun h0 h1 => h.1 (blockPairFamily_forall ha hb hab
      (R := fun s => KPGenuineSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c))
        (D s).topology ε)
      (L := fun s B => KPGenuineLeviSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c))
        (D s).topology ε B)
      (fun s B X τ => letI := (D s).topology; X.obj.IsSubrepresentation
        ((kpNormalizedInduction ((K s).pointwiseMul (determinantTwist H c)) (D s) hn ε
          B).obj τ).obj) Sa Sb XA XB τA τB h0 h1),
    fun h0 h1 => h.2.1 (blockPairFamily_forall ha hb hab
      (R := fun s => KPGenuineSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c))
        (D s).topology ε)
      (L := fun s B => KPGenuineLeviSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c))
        (D s).topology ε B)
      (fun s B X τ => letI := (D s).topology; X.obj.IsQuotient
        ((kpNormalizedInduction ((K s).pointwiseMul (determinantTwist H c)) (D s) hn ε
          B).obj τ).obj) Sa Sb XA XB τA τB h0 h1)⟩

/-- For `0 < q < b - a + 1`, a representation `Z([a, b]_ρ)_ω` embeds in the normalized
induction, along the ordered shape `(deg [a, a + q - 1]_ρ, deg [a + q, b]_ρ)`, of any metaplectic
tensor product for `ω` of representations `Z([a, a + q - 1]_ρ)` and `Z([a + q, b]_ρ)`. Here
`Z(Δ)_ω` is the socle of `Π(Δ)_ω` as in Kaplan, Lapid and Zou, §7.1 (Proposition 7.2); the
embedding comes from induction in stages. -/
theorem KPSegment.isSubrepresentation_initialSplit_of_isKPSegmentSocle
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hqc : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (ωI : Subgroup.center
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (ωT : Subgroup.center
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε)
    (ZI : KPGenuineSmoothRep.{u, u}
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.initial q hq).degree).topology ε)
    (ZT : KPGenuineSmoothRep.{u, u}
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.terminal q hqm).degree).topology ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (Δ.initial q hq) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (Δ.terminal q hqm) ωT ZT)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))
        (fun i => K ((BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).size i)) H c)
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).leviEmbedding F))
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)))
    (hτ : IsGenuineMetaplecticTensorProduct
      (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)) n
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
      (fun i => K ((BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).size i)) H c m hA
      (fun i => D ((BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
          ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm) ZI ZT) ω τ) :
    letI := (D Δ.degree).topology
    Z.obj.IsSubrepresentation ((kpNormalizedInduction
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε
      (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))).obj τ).obj := by
  let _ : TopologicalSpace ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension :=
    (D Δ.degree).topology
  obtain ⟨mZ, τZ, hτZ, hsocZ⟩ := hZ
  obtain ⟨mI, τI, hτI, hsocI⟩ := hZI
  obtain ⟨mT, τT, hτT, hsocT⟩ := hZT
  obtain ⟨mB, τB, hτB, ⟨eB⟩⟩ := exists_mapData_isGenuineMetaplecticTensorProduct_of_shape_eq
    hn hA K H c D ε
    (show Δ.shape = (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).flatten
        (blockPairFamily (T := BlockShape) (Δ.initial q hq).degree_pos
          (Δ.terminal q hqm).degree_pos (Δ.initial_degree_add_terminal_degree q hq hqm)
          (Δ.initial q hq).shape (Δ.terminal q hqm).shape) from
      (Δ.initialSplitShape_flatten q hq hqm).symm) Δ.length_pos
    (Δ.initialSplitShape_flatten_length_pos q hq hqm) Δ.factors
    (fun k => Δ.initialSplitFactors q hq hqm (finSigmaFinEquiv.symm k).1
      (finSigmaFinEquiv.symm k).2)
    (Δ.initialSplitFactors_flatten_heq q hq hqm).symm mZ ω τZ hτZ
  have hsub0 : letI := (D (Δ.initial q hq).degree).topology;
      ZI.obj.IsSubrepresentation ((kpNormalizedInduction
        ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
        (D (Δ.initial q hq).degree) hn ε (Δ.initial q hq).shape).obj τI).obj :=
    (letI := (D (Δ.initial q hq).degree).topology;
      SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsocI :)
  have hsub1 : letI := (D (Δ.terminal q hqm).degree).topology;
      ZT.obj.IsSubrepresentation ((kpNormalizedInduction
        ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
        (D (Δ.terminal q hqm).degree) hn ε (Δ.terminal q hqm).shape).obj τT).obj :=
    (letI := (D (Δ.terminal q hqm).degree).topology;
      SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsocT :)
  have hIB := (hAs.pair (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
    (Δ.initial_degree_add_terminal_degree q hq hqm) (Δ.initial q hq).shape
    (Δ.terminal q hqm).shape (Δ.initialSplitRefinement_length_pos q hq hqm)
    (Δ.initialSplitFactors q hq hqm) (Δ.initialSplitFactors_isIrreducible q hq hqm hb) ZI ZT
    hsocI.1 hsocT.1 mI mT ωI ωT τI τT hτI hτT m (Δ.initialSplitShape_flatten_length_pos q hq hqm)
    mB ω τ τB hτ hτB).1 hsub0 hsub1
  have hIB' : letI := (D Δ.degree).topology;
      ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
        hn ε (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))).obj τ).obj.IsSubrepresentation
      ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
        hn ε Δ.shape).obj τZ).obj :=
    (letI := (D Δ.degree).topology;
      SmoothRep.IsSubrepresentation.trans_iso hIB ((ObjectProperty.ι _).mapIso eB.symm) :)
  have hfin := kpNormalizedInduction_hasFiniteLength_of_tensor
    ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε Δ.shape
    (fun i => K (Δ.shape.size i)) H c mZ (fun i => D (Δ.shape.size i)) hA Δ.length_pos
    Δ.factors ω τZ hτZ (KPSegment.factors_quasicuspidal hn Δ hqc)
  have : Nontrivial τ.obj := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hτ.1
  have : Nontrivial ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree) hn ε (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))).obj τ).obj :=
    kpNormalizedInduction_nontrivial _ (D Δ.degree) hn ε
      (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))
      Δ.degree_pos τ
  exact SmoothRep.isSubrepresentation_of_isIrreducibleSocle hsocZ hfin hIB'


/-- For `0 < q < b - a + 1`, a representation `L([a, b]_ρ)_ω` is a quotient of the normalized
induction, along the ordered shape `(deg [a, a + q - 1]_ρ, deg [a + q, b]_ρ)`, of any metaplectic
tensor product for `ω` of representations `L([a, a + q - 1]_ρ)` and `L([a + q, b]_ρ)`. Here
`L(Δ)_ω` is the cosocle of `Π(Δ)_ω` as in Kaplan, Lapid and Zou, §7.1 (Proposition 7.2); the
quotient map comes from induction in stages. -/
theorem KPSegment.isQuotient_initialSplit_of_isKPSegmentHead
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hqc : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (ωI : Subgroup.center
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (ωT : Subgroup.center
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε)
    (LI : KPGenuineSmoothRep.{u, u}
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.initial q hq).degree).topology ε)
    (LT : KPGenuineSmoothRep.{u, u}
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.terminal q hqm).degree).topology ε)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L)
    (hLI : IsKPSegmentHead hn hA K H c D ε (Δ.initial q hq) ωI LI)
    (hLT : IsKPSegmentHead hn hA K H c D ε (Δ.terminal q hqm) ωT LT)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))
        (fun i => K ((BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).size i)) H c)
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).leviEmbedding F))
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)))
    (hτ : IsGenuineMetaplecticTensorProduct
      (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)) n
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
      (fun i => K ((BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).size i)) H c m hA
      (fun i => D ((BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
          ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm) LI LT) ω τ) :
    letI := (D Δ.degree).topology
    L.obj.IsQuotient ((kpNormalizedInduction
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε
      (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))).obj τ).obj := by
  let _ : TopologicalSpace ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension :=
    (D Δ.degree).topology
  obtain ⟨mZ, τZ, hτZ, hheadL⟩ := hL
  obtain ⟨mI, τI, hτI, hheadI⟩ := hLI
  obtain ⟨mT, τT, hτT, hheadT⟩ := hLT
  obtain ⟨mB, τB, hτB, ⟨eB⟩⟩ := exists_mapData_isGenuineMetaplecticTensorProduct_of_shape_eq
    hn hA K H c D ε
    (show Δ.shape = (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm)).flatten
        (blockPairFamily (T := BlockShape) (Δ.initial q hq).degree_pos
          (Δ.terminal q hqm).degree_pos (Δ.initial_degree_add_terminal_degree q hq hqm)
          (Δ.initial q hq).shape (Δ.terminal q hqm).shape) from
      (Δ.initialSplitShape_flatten q hq hqm).symm) Δ.length_pos
    (Δ.initialSplitShape_flatten_length_pos q hq hqm) Δ.factors
    (fun k => Δ.initialSplitFactors q hq hqm (finSigmaFinEquiv.symm k).1
      (finSigmaFinEquiv.symm k).2)
    (Δ.initialSplitFactors_flatten_heq q hq hqm).symm mZ ω τZ hτZ
  have hquo0 : letI := (D (Δ.initial q hq).degree).topology;
      LI.obj.IsQuotient ((kpNormalizedInduction
        ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
        (D (Δ.initial q hq).degree) hn ε (Δ.initial q hq).shape).obj τI).obj :=
    (letI := (D (Δ.initial q hq).degree).topology;
      SmoothRep.IsQuotient.of_isIrreducibleHead hheadI :)
  have hquo1 : letI := (D (Δ.terminal q hqm).degree).topology;
      LT.obj.IsQuotient ((kpNormalizedInduction
        ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
        (D (Δ.terminal q hqm).degree) hn ε (Δ.terminal q hqm).shape).obj τT).obj :=
    (letI := (D (Δ.terminal q hqm).degree).topology;
      SmoothRep.IsQuotient.of_isIrreducibleHead hheadT :)
  have hIB := (hAs.pair (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
    (Δ.initial_degree_add_terminal_degree q hq hqm) (Δ.initial q hq).shape
    (Δ.terminal q hqm).shape (Δ.initialSplitRefinement_length_pos q hq hqm)
    (Δ.initialSplitFactors q hq hqm) (Δ.initialSplitFactors_isIrreducible q hq hqm hb) LI LT
    hheadI.1 hheadT.1 mI mT ωI ωT τI τT hτI hτT m (Δ.initialSplitShape_flatten_length_pos q hq hqm)
    mB ω τ τB hτ hτB).2 hquo0 hquo1
  have hIB' : letI := (D Δ.degree).topology;
      ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
        hn ε (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))).obj τ).obj.IsQuotient
      ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
        hn ε Δ.shape).obj τZ).obj :=
    (letI := (D Δ.degree).topology;
      SmoothRep.IsQuotient.trans_iso hIB ((ObjectProperty.ι _).mapIso eB.symm) :)
  have hfin := kpNormalizedInduction_hasFiniteLength_of_tensor
    ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε Δ.shape
    (fun i => K (Δ.shape.size i)) H c mZ (fun i => D (Δ.shape.size i)) hA Δ.length_pos
    Δ.factors ω τZ hτZ (KPSegment.factors_quasicuspidal hn Δ hqc)
  have : Nontrivial τ.obj := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hτ.1
  have : Nontrivial ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree) hn ε (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))).obj τ).obj :=
    kpNormalizedInduction_nontrivial _ (D Δ.degree) hn ε
      (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))
      Δ.degree_pos τ
  exact SmoothRep.isQuotient_of_isIrreducibleHead hheadL hfin hIB'

end Embedding

/-- `KPProductAssociativityStatement` gives `KPProductAssociativityFor` for the
Kazhdan–Patterson cocycles. -/
theorem kpProductAssociativityFor_of_statement
    (hAssoc : KPProductAssociativityStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPProductAssociativityFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c
      D ε := by
  have h := hAssoc F n hζ hn hA H hH c hc ψ hψ D ε
  exact h

end Langlands.KazhdanPatterson
