import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Covering.KazhdanPatterson.KPParabolicReciprocity
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof
import Langlands.Representation.Geometric.WeylDefinitions
import Langlands.Group.GL.AdjacentMergeShape

/-! # Splitting the uniform shape of a segment into two subsegments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u uF uA uV

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A metaplectic tensor product on a block shape `B` transports along an equality `B = B'` of
block shapes and a matching family of factors: there is a metaplectic tensor product on `B'`,
for any comparison of extensions, whose normalized induction is isomorphic. -/
theorem exists_isGenuineMetaplecticTensorProduct_of_shape_eq {r : ℕ} {B B' : BlockShape r}
    (h : B = B') (hB : 0 < B.length) (hB' : 0 < B'.length)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u}
      ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε)
    (π' : ∀ i : Fin B'.length, KPGenuineSmoothRep.{u, u}
      ((K (B'.size i)).pointwiseMul (determinantTwist H c)) (D (B'.size i)).topology ε)
    (hπ : HEq π π')
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B.leviEmbedding F))
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B' (fun i => K (B'.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B'.leviEmbedding F))
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn
      (D r) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ) :
    ∃ τ' : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
        (D r).topology ε B',
      IsGenuineMetaplecticTensorProduct B' n ((K r).pointwiseMul (determinantTwist H c)) hn
        (D r) ε (fun i => K (B'.size i)) H c m' hA (fun i => D (B'.size i)) hB' π' ω τ' ∧
      Nonempty ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
          B).obj τ ≅
        (kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
          B').obj τ') := by
  subst h
  obtain rfl := eq_of_heq hπ
  exact ⟨τ, (isGenuineMetaplecticTensorProduct_iff_of_comparison B n _ hn (D r) ε _ H c m m'
    hA _ hB π ω τ).mp hτ, ⟨Iso.refl _⟩⟩

/-- A metaplectic tensor product on a block shape `B` transports along an equality `B = B'` of
block shapes and a matching family of factors: there are a comparison of extensions and a
metaplectic tensor product on `B'` whose normalized induction is isomorphic. -/
theorem exists_mapData_isGenuineMetaplecticTensorProduct_of_shape_eq {r : ℕ}
    {B B' : BlockShape r} (h : B = B') (hB : 0 < B.length) (hB' : 0 < B'.length)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u}
      ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε)
    (π' : ∀ i : Fin B'.length, KPGenuineSmoothRep.{u, u}
      ((K (B'.size i)).pointwiseMul (determinantTwist H c)) (D (B'.size i)).topology ε)
    (hπ : HEq π π')
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B.leviEmbedding F))
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn
      (D r) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ) :
    ∃ (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B' (fun i => K (B'.size i)) H c)
        ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (B'.leviEmbedding F))
      (τ' : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
        (D r).topology ε B'),
      IsGenuineMetaplecticTensorProduct B' n ((K r).pointwiseMul (determinantTwist H c)) hn
        (D r) ε (fun i => K (B'.size i)) H c m' hA (fun i => D (B'.size i)) hB' π' ω τ' ∧
      Nonempty ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
          B).obj τ ≅
        (kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
          B').obj τ') := by
  subst h
  obtain rfl := eq_of_heq hπ
  exact ⟨m, τ, hτ, ⟨Iso.refl _⟩⟩

end Transport

namespace KPSegment

section Split

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A]
  {σ : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A}
  {D : ∀ r : ℕ, LocalSplitData (projection (σ r))} {ε : FaithfulCoefficientCharacter A}
  (Δ : KPSegment.{uF, uA, uV} σ D ε) (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)

/-- The refinement of the two blocks of `Δ.initialSplitShape q` into the uniform shapes of the
initial subsegment `Δ.initial q` and the terminal subsegment `Δ.terminal q`. -/
def initialSplitRefinement : Geometric.BlockRefinement (Δ.initialSplitShape q hq hqm) :=
  blockPairFamily (T := BlockShape) (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
    (Δ.initial_degree_add_terminal_degree q hq hqm) (Δ.initial q hq).shape
    (Δ.terminal q hqm).shape

/-- The refinement of the two blocks of `Δ.terminalSplitShape q` into the uniform shapes of the
terminal subsegment `Δ.terminal q` and the initial subsegment `Δ.initial q`. -/
def terminalSplitRefinement : Geometric.BlockRefinement (Δ.terminalSplitShape q hq hqm) :=
  blockPairFamily (T := BlockShape) (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
    ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))
    (Δ.terminal q hqm).shape (Δ.initial q hq).shape

theorem initialSplitRefinement_size (i : Fin 2)
    (l : Fin (Δ.initialSplitRefinement q hq hqm i).length) :
    (Δ.initialSplitRefinement q hq hqm i).size l = Δ.rank := by
  fin_cases i <;> rfl

theorem terminalSplitRefinement_size (i : Fin 2)
    (l : Fin (Δ.terminalSplitRefinement q hq hqm i).length) :
    (Δ.terminalSplitRefinement q hq hqm i).size l = Δ.rank := by
  fin_cases i <;> rfl

theorem initialSplitRefinement_length_pos (i : Fin 2) :
    0 < (Δ.initialSplitRefinement q hq hqm i).length := by
  fin_cases i
  exacts [(Δ.initial q hq).length_pos, (Δ.terminal q hqm).length_pos]

theorem terminalSplitRefinement_length_pos (i : Fin 2) :
    0 < (Δ.terminalSplitRefinement q hq hqm i).length := by
  fin_cases i
  exacts [(Δ.terminal q hqm).length_pos, (Δ.initial q hq).length_pos]

theorem initialSplitShape_flatten_length :
    ((Δ.initialSplitShape q hq hqm).flatten (Δ.initialSplitRefinement q hq hqm)).length =
      Δ.length := by
  change ∑ i : Fin 2, (Δ.initialSplitRefinement q hq hqm i).length = Δ.length
  rw [Fin.sum_univ_two]
  exact Nat.add_sub_cancel' hqm.le

theorem terminalSplitShape_flatten_length :
    ((Δ.terminalSplitShape q hq hqm).flatten (Δ.terminalSplitRefinement q hq hqm)).length =
      Δ.length := by
  change ∑ i : Fin 2, (Δ.terminalSplitRefinement q hq hqm i).length = Δ.length
  rw [Fin.sum_univ_two]
  exact Nat.sub_add_cancel hqm.le

theorem initialSplitShape_flatten_length_pos :
    0 < ((Δ.initialSplitShape q hq hqm).flatten (Δ.initialSplitRefinement q hq hqm)).length := by
  rw [Δ.initialSplitShape_flatten_length q hq hqm]
  exact Δ.length_pos

theorem terminalSplitShape_flatten_length_pos :
    0 < ((Δ.terminalSplitShape q hq hqm).flatten (Δ.terminalSplitRefinement q hq hqm)).length := by
  rw [Δ.terminalSplitShape_flatten_length q hq hqm]
  exact Δ.length_pos

/-- Flattening the initial split refinement gives back the uniform shape of `Δ`. -/
theorem initialSplitShape_flatten :
    (Δ.initialSplitShape q hq hqm).flatten (Δ.initialSplitRefinement q hq hqm) = Δ.shape :=
  BlockShape.ext_of_size (Δ.initialSplitShape_flatten_length q hq hqm) fun _ =>
    Δ.initialSplitRefinement_size q hq hqm _ _

/-- Flattening the terminal split refinement gives back the uniform shape of `Δ`. -/
theorem terminalSplitShape_flatten :
    (Δ.terminalSplitShape q hq hqm).flatten (Δ.terminalSplitRefinement q hq hqm) = Δ.shape :=
  BlockShape.ext_of_size (Δ.terminalSplitShape_flatten_length q hq hqm) fun _ =>
    Δ.terminalSplitRefinement_size q hq hqm _ _

/-- The family over the refined blocks of `Δ.initialSplitShape q`: the members of the initial
subsegment `Δ.initial q` on the first block, those of the terminal subsegment `Δ.terminal q` on
the second. -/
def initialSplitFactors :
    ∀ (i : Fin (Δ.initialSplitShape q hq hqm).length)
      (l : Fin (Δ.initialSplitRefinement q hq hqm i).length),
      letI : TopologicalSpace (σ ((Δ.initialSplitRefinement q hq hqm i).size l)).Extension :=
        (D ((Δ.initialSplitRefinement q hq hqm i).size l)).topology
      GenuineSmoothRep.{uA, max uF uA, uV}
        (inl (σ ((Δ.initialSplitRefinement q hq hqm i).size l))) ε :=
  Fin.cons (α := fun i => ∀ l : Fin (Δ.initialSplitRefinement q hq hqm i).length,
      letI : TopologicalSpace (σ ((Δ.initialSplitRefinement q hq hqm i).size l)).Extension :=
        (D ((Δ.initialSplitRefinement q hq hqm i).size l)).topology
      GenuineSmoothRep.{uA, max uF uA, uV}
        (inl (σ ((Δ.initialSplitRefinement q hq hqm i).size l))) ε)
    (Δ.initial q hq).factors (Fin.cons (Δ.terminal q hqm).factors finZeroElim)

/-- The family over the refined blocks of `Δ.terminalSplitShape q`: the members of the terminal
subsegment `Δ.terminal q` in decreasing order on the first block, those of the initial subsegment
`Δ.initial q` in decreasing order on the second. -/
def terminalSplitFactorsDown :
    ∀ (i : Fin (Δ.terminalSplitShape q hq hqm).length)
      (l : Fin (Δ.terminalSplitRefinement q hq hqm i).length),
      letI : TopologicalSpace (σ ((Δ.terminalSplitRefinement q hq hqm i).size l)).Extension :=
        (D ((Δ.terminalSplitRefinement q hq hqm i).size l)).topology
      GenuineSmoothRep.{uA, max uF uA, uV}
        (inl (σ ((Δ.terminalSplitRefinement q hq hqm i).size l))) ε :=
  Fin.cons (α := fun i => ∀ l : Fin (Δ.terminalSplitRefinement q hq hqm i).length,
      letI : TopologicalSpace (σ ((Δ.terminalSplitRefinement q hq hqm i).size l)).Extension :=
        (D ((Δ.terminalSplitRefinement q hq hqm i).size l)).topology
      GenuineSmoothRep.{uA, max uF uA, uV}
        (inl (σ ((Δ.terminalSplitRefinement q hq hqm i).size l))) ε)
    (Δ.terminal q hqm).factorsDown (Fin.cons (Δ.initial q hq).factorsDown finZeroElim)

/-- If the base of `Δ` is irreducible, every member of the initial split family is
irreducible. -/
theorem initialSplitFactors_isIrreducible
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (i : Fin (Δ.initialSplitShape q hq hqm).length)
    (l : Fin (Δ.initialSplitRefinement q hq hqm i).length) :
    letI := (D ((Δ.initialSplitRefinement q hq hqm i).size l)).topology
    (Δ.initialSplitFactors q hq hqm i l).obj.IsIrreducible := by
  fin_cases i
  exacts [(Δ.initial q hq).member_isIrreducible l hb,
    (Δ.terminal q hqm).member_isIrreducible l hb]

/-- If the base of `Δ` is irreducible, every member of the terminal split family is
irreducible. -/
theorem terminalSplitFactorsDown_isIrreducible
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (i : Fin (Δ.terminalSplitShape q hq hqm).length)
    (l : Fin (Δ.terminalSplitRefinement q hq hqm i).length) :
    letI := (D ((Δ.terminalSplitRefinement q hq hqm i).size l)).topology
    (Δ.terminalSplitFactorsDown q hq hqm i l).obj.IsIrreducible := by
  fin_cases i
  exacts [(Δ.terminal q hqm).member_isIrreducible _ hb,
    (Δ.initial q hq).member_isIrreducible _ hb]

/-- Flattening the initial split family gives the family `Δ.factors`. -/
theorem initialSplitFactors_flatten_heq :
    HEq (fun k : Fin ((Δ.initialSplitShape q hq hqm).flatten
        (Δ.initialSplitRefinement q hq hqm)).length =>
      Δ.initialSplitFactors q hq hqm (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)
      Δ.factors := by
  have hlen := Δ.initialSplitShape_flatten_length q hq hqm
  refine Function.hfunext (congrArg Fin hlen) fun a a' haa' => ?_
  have hv : (a : ℕ) = a' := (Fin.heq_ext_iff hlen).mp haa'
  have ha : finSigmaFinEquiv (finSigmaFinEquiv.symm a) = a := Equiv.apply_symm_apply _ _
  generalize finSigmaFinEquiv.symm a = p at ha ⊢
  obtain ⟨i, l⟩ := p
  fin_cases i
  · have hl : (l : ℕ) = a' := by
      rw [← hv, ← ha, finSigmaFinEquiv_apply]
      simp
    refine heq_of_eq ?_
    show Δ.member (l : ℕ) = Δ.member (a' : ℕ)
    rw [hl]
  · have hl : q + (l : ℕ) = a' := by
      rw [← hv, ← ha, finSigmaFinEquiv_apply]
      simp
      rfl
    refine heq_of_eq ?_
    show (Δ.terminal q hqm).member (l : ℕ) = Δ.member (a' : ℕ)
    rw [terminal_member, hl]

/-- Flattening the terminal split family gives the family `Δ.factorsDown`. -/
theorem terminalSplitFactorsDown_flatten_heq :
    HEq (fun k : Fin ((Δ.terminalSplitShape q hq hqm).flatten
        (Δ.terminalSplitRefinement q hq hqm)).length =>
      Δ.terminalSplitFactorsDown q hq hqm (finSigmaFinEquiv.symm k).1
        (finSigmaFinEquiv.symm k).2)
      Δ.factorsDown := by
  have hlen := Δ.terminalSplitShape_flatten_length q hq hqm
  refine Function.hfunext (congrArg Fin hlen) fun a a' haa' => ?_
  have hv : (a : ℕ) = a' := (Fin.heq_ext_iff hlen).mp haa'
  have ha : finSigmaFinEquiv (finSigmaFinEquiv.symm a) = a := Equiv.apply_symm_apply _ _
  generalize finSigmaFinEquiv.symm a = p at ha ⊢
  obtain ⟨i, l⟩ := p
  fin_cases i
  · have hl : (l : ℕ) = a' := by
      rw [← hv, ← ha, finSigmaFinEquiv_apply]
      simp
    have hlt : (l : ℕ) < Δ.length - q := l.isLt
    refine heq_of_eq ?_
    show (Δ.terminal q hqm).member ((Δ.length - q) - 1 - (l : ℕ)) =
      Δ.member (Δ.length - 1 - (a' : ℕ))
    rw [terminal_member]
    congr 1
    omega
  · have hl : (Δ.length - q) + (l : ℕ) = a' := by
      rw [← hv, ← ha, finSigmaFinEquiv_apply]
      simp
      rfl
    have hlt : (l : ℕ) < q := l.isLt
    refine heq_of_eq ?_
    show Δ.member (q - 1 - (l : ℕ)) = Δ.member (Δ.length - 1 - (a' : ℕ))
    congr 1
    omega

end Split

end KPSegment

end Langlands.KazhdanPatterson
