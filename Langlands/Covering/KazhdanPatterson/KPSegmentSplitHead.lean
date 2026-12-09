import Langlands.Covering.KazhdanPatterson.KPSegmentEmbedding

/-! # Irreducible heads of products attached to split segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u uG uV

section Transfer

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A nonzero quotient of a finite-length smooth representation has the same irreducible
cosocle when the source has an irreducible cosocle. -/
theorem _root_.Langlands.SmoothRep.isIrreducibleHead_of_isQuotient
    {P Q L : SmoothRep.{0, uG, uV} ℂ G}
    (h : IsIrreducibleHead P.representation L.representation) (hP : P.HasFiniteLength)
    (hQ : Q.IsQuotient P) [Nontrivial Q] :
    IsIrreducibleHead Q.representation L.representation := by
  obtain ⟨g, hg⟩ := SmoothRep.isQuotient_of_isIrreducibleHead h hP hQ
  obtain ⟨f, hf⟩ := hQ
  let F := SmoothRep.hom f
  let q := SmoothRep.hom g
  obtain ⟨hirr, p, hp, hker⟩ := h
  refine ⟨hirr, q, hg, fun W _ _ π hπ j hj => ?_⟩
  apply Submodule.comap_injective_of_surjective (f := F.toLinearMap) hf
  exact (LinearMap.ker_comp _ _).symm.trans
    ((hker W π hπ (j.comp F) (hj.comp hf)).trans
      ((hker L L.representation hirr (q.comp F) (hg.comp hf)).symm.trans
        (LinearMap.ker_comp _ _)))

end Transfer

section Embedding

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- For `0 < q < b - a + 1`, a representation `L([a, b]_ρ)_ω` is the irreducible head of the normalized
induction, along the ordered shape `(deg [a, a + q - 1]_ρ, deg [a + q, b]_ρ)`, of any metaplectic
tensor product for `ω` of representations `L([a, a + q - 1]_ρ)` and `L([a + q, b]_ρ)`. Here
`L(Δ)_ω` is the cosocle of `Π(Δ)_ω` as in Kaplan, Lapid and Zou, §7.1 (Proposition 7.2); the
quotient map comes from induction in stages. -/
theorem KPSegment.isIrreducibleHead_initialSplit_of_isKPSegmentHead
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
    IsIrreducibleHead ((kpNormalizedInduction
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε
      (BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
        (Δ.initial_degree_add_terminal_degree q hq hqm))).obj τ).obj.representation
      L.obj.representation := by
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
  exact SmoothRep.isIrreducibleHead_of_isQuotient hheadL hfin hIB'

end Embedding

end Langlands.KazhdanPatterson
