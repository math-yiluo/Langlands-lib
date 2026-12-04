import Langlands.Covering.KazhdanPatterson.KPOneBlockMetaplecticTensor
import Langlands.Covering.KazhdanPatterson.RefinedCoveredTensorQuotient
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Representation.Classification.SegmentEdgeFactorHypotheses

/-! # Block families on an adjacent merge of the uniform shape -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

section Shapes

variable {m d : ℕ} (hd : 0 < d) {p : ℕ} (hp : p + 1 < m)

set_option quotPrecheck false

local notation "BI" => BlockShape.uniform m d hd
local notation "Bc" => BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp
local notation "Sc" => BlockShape.adjacentRefinement (BlockShape.uniform m d hd) p hp

/-- The merged block of the adjacent merge of the uniform shape has size `2 d`. -/
theorem adjacentMerge_uniform_size_merged (i : Fin (Bc).length) (hi : i.val = p) :
    (Bc).size i = 2 * d := by
  change (BI).adjacentMergeSize p hp i = 2 * d
  unfold BlockShape.adjacentMergeSize
  split_ifs with h1
  · omega
  · show d + d = 2 * d
    omega

/-- Every other block of the adjacent merge of the uniform shape has size `d`. -/
theorem adjacentMerge_uniform_size_single (i : Fin (Bc).length) (hi : i.val ≠ p) :
    (Bc).size i = d := by
  change (BI).adjacentMergeSize p hp i = d
  unfold BlockShape.adjacentMergeSize
  split_ifs <;> rfl

theorem adjacentRefinement_length_pos (i : Fin (Bc).length) : 0 < ((Sc) i).length := by
  change 0 < (BI).adjacentInnerLength p i
  unfold BlockShape.adjacentInnerLength
  split_ifs <;> norm_num

/-- The original block at the first position of a merged block. -/
def adjacentLabel (i : Fin (Bc).length) : Fin m :=
  (BI).adjacentBlockEquiv p hp ⟨i, ⟨0, adjacentRefinement_length_pos hd hp i⟩⟩

theorem adjacentLabel_val (i : Fin (Bc).length) :
    (adjacentLabel hd hp i).val = i.val + if p < i.val then 1 else 0 := by
  have h := (BI).adjacentBlockEquiv_val p hp ⟨i, ⟨0, adjacentRefinement_length_pos hd hp i⟩⟩
  rw [adjacentLabel]
  simpa using h

/-- The flattened refinement has the length of the uniform shape. -/
theorem adjacent_flatten_length : ((Bc).flatten (Sc)).length = m :=
  (BI).sum_adjacentInnerLength p hp

/-- Flattening the adjacent refinement recovers the uniform shape. -/
theorem adjacent_flatten_eq_uniform : (Bc).flatten (Sc) = BI :=
  BlockShape.ext_of_size (adjacent_flatten_length hd hp) fun _ => rfl

/-- A block of the adjacent refinement away from the merged slot is the one-block shape. -/
theorem adjacentRefinement_eq_oneBlockShape (i : Fin (Bc).length) (hi : i.val ≠ p) :
    (Sc) i = CuspidalSupport.LeviAdmissibility.oneBlock ((Bc).size i) ((Bc).positive i) := by
  have hl : ((Sc) i).length = 1 := (BI).adjacentRefinement_length_of_ne p hp i hi
  refine BlockShape.ext_of_size hl fun j => ?_
  exact (adjacentMerge_uniform_size_single hd hp i hi).symm

/-- The merged block of the adjacent refinement is the uniform two-block shape. -/
theorem heq_adjacentRefinement_merged (i : Fin (Bc).length) (hi : i.val = p) :
    HEq ((Sc) i) (BlockShape.uniform 2 d hd) := by
  have hs := adjacentMerge_uniform_size_merged hd hp i hi
  have hl : ((Sc) i).length = 2 := by
    change (BI).adjacentInnerLength p i = 2
    unfold BlockShape.adjacentInnerLength
    split_ifs with h
    · rfl
    · exact absurd hi h
  have he : (Sc) i = (BlockShape.uniform 2 d hd).rankCast hs.symm :=
    BlockShape.ext_of_size hl fun _ => rfl
  rw [he]
  exact (Langlands.Classification.SegmentEdge.heq_rankCast _ _).symm

end Shapes

section Families

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d) {p : ℕ} (hp : p + 1 < m)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "BI" => BlockShape.uniform m d hd
local notation "Bc" => BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp
local notation "Sc" => BlockShape.adjacentRefinement (BlockShape.uniform m d hd) p hp

/-- Transport of a genuine representation of the cover family along an equality of ranks. -/
def rankCastRep {s t : ℕ} (h : s = t) (π : KPFamilyRep K H c ε D s) : KPFamilyRep K H c ε D t :=
  h ▸ π

theorem heq_rankCastRep {s t : ℕ} (h : s = t) (π : KPFamilyRep K H c ε D s) :
    HEq (rankCastRep K H c ε D h π) π := by
  subst h
  rfl

private theorem heq_eqRec_familyRep {s t : ℕ} (h : s = t) (π : KPFamilyRep K H c ε D s) :
    HEq (h ▸ π : KPFamilyRep K H c ε D t) π := by
  subst h
  rfl

/-- The nested reading of a flattened family is heterogeneously equal to the family itself. -/
theorem heq_nestedRankRep {r : ℕ} (B : BlockShape r) (S : BlockRefinement B)
    (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))
    (i : Fin B.length) (j : Fin (S i).length) :
    HEq (nestedRankRep B S K H c ε D α i j) (α (B.flattenBlockEquiv S ⟨i, j⟩)) := by
  unfold nestedRankRep
  exact heq_eqRec_familyRep K H c ε D _ _

theorem rankCastRep_isIrreducible {s t : ℕ} (h : s = t) (π : KPFamilyRep K H c ε D s)
    (hπ : letI := (D s).topology; π.obj.IsIrreducible) :
    letI := (D t).topology; (rankCastRep K H c ε D h π).obj.IsIrreducible := by
  subst h
  exact hπ

/-- The block family on the adjacent merge: the representation `δ` of the cover of rank `2 d` in
the merged block and the representations `λ` of the original blocks elsewhere. -/
def adjacentCoarseFamily (lam : Fin m → KPFamilyRep K H c ε D d)
    (δ : KPFamilyRep K H c ε D (2 * d)) (i : Fin (Bc).length) :
    KPFamilyRep K H c ε D ((Bc).size i) :=
  if h : i.val = p then rankCastRep K H c ε D (adjacentMerge_uniform_size_merged hd hp i h).symm δ
  else rankCastRep K H c ε D (adjacentMerge_uniform_size_single hd hp i h).symm
    (lam (adjacentLabel hd hp i))

/-- The family `λ` on the flattened adjacent refinement, numbered as the uniform shape. -/
def adjacentFineFamily (lam : Fin m → KPFamilyRep K H c ε D d)
    (k : Fin ((Bc).flatten (Sc)).length) :
    KPFamilyRep K H c ε D (((Bc).flatten (Sc)).size k) :=
  lam (Fin.cast (adjacent_flatten_length hd hp) k)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cast_flattenBlockEquiv_adjacent (q : (i : Fin (Bc).length) × Fin ((Sc) i).length) :
    Fin.cast (adjacent_flatten_length hd hp) ((Bc).flattenBlockEquiv (Sc) q) =
      (BI).adjacentBlockEquiv p hp q :=
  Fin.ext rfl

theorem heq_adjacentCoarseFamily_merged (lam : Fin m → KPFamilyRep K H c ε D d)
    (δ : KPFamilyRep K H c ε D (2 * d)) (i : Fin (Bc).length) (hi : i.val = p) :
    HEq (adjacentCoarseFamily hd hp K H c ε D lam δ i) δ := by
  unfold adjacentCoarseFamily
  rw [dite_eq_left_of_eq_true (eq_true hi)]
  exact heq_rankCastRep K H c ε D _ δ

theorem heq_nested_adjacent_single (lam : Fin m → KPFamilyRep K H c ε D d)
    (δ : KPFamilyRep K H c ε D (2 * d)) (i : Fin (Bc).length) (hi : i.val ≠ p) :
    HEq (nestedRankRep (Bc) (Sc) K H c ε D (adjacentFineFamily hd hp K H c ε D lam) i)
      (fun _ : Fin 1 => adjacentCoarseFamily hd hp K H c ε D lam δ i) := by
  have hl : ((Sc) i).length = 1 := (BI).adjacentRefinement_length_of_ne p hp i hi
  apply Function.hfunext (congrArg Fin hl)
  intro j _ _
  have hj : j = ⟨0, adjacentRefinement_length_pos hd hp i⟩ := Fin.ext (by have := j.isLt; omega)
  subst hj
  refine (heq_nestedRankRep K H c ε D (Bc) (Sc) _ i _).trans ?_
  unfold adjacentCoarseFamily
  rw [dite_eq_right_of_eq_false (eq_false hi)]
  refine HEq.trans ?_ (heq_rankCastRep K H c ε D _ _).symm
  unfold adjacentFineFamily
  rw [cast_flattenBlockEquiv_adjacent]
  rfl

theorem heq_nested_adjacent_merged (lam : Fin m → KPFamilyRep K H c ε D d)
    (i : Fin (Bc).length) (hi : i.val = p) :
    HEq (nestedRankRep (Bc) (Sc) K H c ε D (adjacentFineFamily hd hp K H c ε D lam) i)
      (fun j : Fin 2 => lam ⟨p + j.val, by omega⟩) := by
  have hl : ((Sc) i).length = 2 := by
    change (BI).adjacentInnerLength p i = 2
    unfold BlockShape.adjacentInnerLength
    split_ifs with h
    · rfl
    · exact absurd hi h
  apply Function.hfunext (congrArg Fin hl)
  intro j j' hjj
  have hv : j.val = j'.val := (Fin.heq_ext_iff hl).mp hjj
  refine (heq_nestedRankRep K H c ε D (Bc) (Sc) _ i j).trans ?_
  unfold adjacentFineFamily
  rw [cast_flattenBlockEquiv_adjacent]
  apply heq_of_eq
  apply congrArg lam
  apply Fin.ext
  have h := BlockShape.adjacentBlockEquiv_val (BI) p hp ⟨i, j⟩
  simp only [show ¬ (p < i.val) by omega, ite_false] at h
  change ((BI).adjacentBlockEquiv p hp ⟨i, j⟩).val = p + j'.val
  omega

end Families

section Inner

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d) {p : ℕ} (hp : p + 1 < m)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

set_option quotPrecheck false

local notation "BI" => BlockShape.uniform m d hd
local notation "Bc" => BlockShape.adjacentMerge (BlockShape.uniform m d hd) p hp
local notation "Sc" => BlockShape.adjacentRefinement (BlockShape.uniform m d hd) p hp

/-- A central character survives transport along an equality of ranks. -/
theorem exists_centralCharacter_rankCastRep {s t : ℕ} (h : s = t) (π : KPFamilyRep K H c ε D s)
    (hπ : ∃ ω : Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
      letI := (D s).topology;
      ∀ (z : Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension) (v : π.obj),
        π.obj.representation (z : ((K s).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v) :
    ∃ ω : Subgroup.center ((K t).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
      letI := (D t).topology;
      ∀ (z : Subgroup.center ((K t).pointwiseMul (determinantTwist H c)).Extension)
        (v : (rankCastRep K H c ε D h π).obj),
        (rankCastRep K H c ε D h π).obj.representation
          (z : ((K t).pointwiseMul (determinantTwist H c)).Extension) v = (ω z : ℂ) • v := by
  subst h
  exact hπ

include hA in
/-- A metaplectic tensor product on the uniform two-block shape of rank `2 d`, transported to any
shape heterogeneously equal to it, for any comparison. -/
theorem exists_isGenuineMetaplecticTensorProduct_of_heq_uniformTwo {s : ℕ} (hs : s = 2 * d)
    (S' : BlockShape s) (hS' : HEq S' (BlockShape.uniform 2 d hd))
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle S' (fun j => K (S'.size j)) H c)
      ((K s).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (S'.leviEmbedding F))
    (hpos : 0 < S'.length)
    (α' : ∀ j : Fin S'.length, KPFamilyRep K H c ε D (S'.size j))
    (ρ₂ : ∀ j : Fin (BlockShape.uniform 2 d hd).length,
      KPFamilyRep K H c ε D ((BlockShape.uniform 2 d hd).size j))
    (hα' : HEq α' ρ₂) (π' : KPFamilyRep K H c ε D s) (δ : KPFamilyRep K H c ε D (2 * d))
    (hπ' : HEq π' δ)
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform 2 d hd)
        (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c)
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((BlockShape.uniform 2 d hd).leviEmbedding F))
    (ω : Subgroup.center ((K (2 * d)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hδ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) hn (D (2 * d)) ε
      (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c mB hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.zero_lt_two ρ₂ ω
      ((kpNormalizedJacquet ((K (2 * d)).pointwiseMul (determinantTwist H c)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj δ)) :
    ∃ ω' : Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct S' n ((K s).pointwiseMul (determinantTwist H c)) hn (D s) ε
        (fun j => K (S'.size j)) H c m' hA (fun j => D (S'.size j)) hpos α' ω'
        ((kpNormalizedJacquet ((K s).pointwiseMul (determinantTwist H c)) (D s) hn ε S').obj π') := by
  subst hs
  obtain rfl := eq_of_heq hS'
  obtain rfl := eq_of_heq hα'
  obtain rfl := eq_of_heq hπ'
  exact ⟨ω, (isGenuineMetaplecticTensorProduct_iff_of_comparison (BlockShape.uniform 2 d hd) n
    ((K (2 * d)).pointwiseMul (determinantTwist H c)) hn (D (2 * d)) ε
    (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c m' mB hA
    (fun i => D ((BlockShape.uniform 2 d hd).size i)) hpos α' ω _).mpr hδ⟩

include hA in
/-- **Inner tensors of the adjacent coarse family.** In each block of the adjacent merge, the
normalized Jacquet module of the coarse factor along the adjacent refinement is a metaplectic
tensor product of the nested fine factors, for comparisons with trivial cochain in every block
(only the unmerged blocks use this hypothesis). In the merged block this is the given tensor property of `δ`; elsewhere it is the
one-block statement. -/
theorem exists_adjacent_inner_tensor (lam : Fin m → KPFamilyRep K H c ε D d)
    (hlam : ∀ k, letI := (D d).topology; (lam k).obj.IsIrreducible)
    (hlamω : ∀ k, ∃ ω : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
      letI := (D d).topology;
      ∀ (z : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension)
        (v : (lam k).obj),
        (lam k).obj.representation (z : ((K d).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v)
    (δ : KPFamilyRep K H c ε D (2 * d))
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform 2 d hd)
        (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c)
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((BlockShape.uniform 2 d hd).leviEmbedding F))
    (ω₂ : Subgroup.center ((K (2 * d)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hδ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n
      ((K (2 * d)).pointwiseMul (determinantTwist H c)) hn (D (2 * d)) ε
      (fun i => K ((BlockShape.uniform 2 d hd).size i)) H c mB hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.zero_lt_two
      (fun j => lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩) ω₂
      ((kpNormalizedJacquet ((K (2 * d)).pointwiseMul (determinantTwist H c)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj δ))
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
      (blockLeviCocycle ((Sc) i) (fun j => K (((Sc) i).size j)) H c)
      ((K ((Bc).size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      (((Sc) i).leviEmbedding F))
    (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1) (i : Fin (Bc).length) :
    ∃ ω' : Subgroup.center ((K ((Bc).size i)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct ((Sc) i) n ((K ((Bc).size i)).pointwiseMul
          (determinantTwist H c)) hn (D ((Bc).size i)) ε (fun j => K (((Sc) i).size j)) H c (mᵢ i)
        hA (fun j => D (((Sc) i).size j)) (adjacentRefinement_length_pos hd hp i)
        (nestedRankRep (Bc) (Sc) K H c ε D (adjacentFineFamily hd hp K H c ε D lam) i) ω'
        ((kpNormalizedJacquet ((K ((Bc).size i)).pointwiseMul (determinantTwist H c))
          (D ((Bc).size i)) hn ε ((Sc) i)).obj (adjacentCoarseFamily hd hp K H c ε D lam δ i)) := by
  by_cases hi : i.val = p
  · exact exists_isGenuineMetaplecticTensorProduct_of_heq_uniformTwo hd K hn H c ε D hA
      (adjacentMerge_uniform_size_merged hd hp i hi) ((Sc) i)
      (heq_adjacentRefinement_merged hd hp i hi) (mᵢ i) (adjacentRefinement_length_pos hd hp i)
      _ _ (heq_nested_adjacent_merged hd hp K H c ε D lam i hi) _ δ
      (heq_adjacentCoarseFamily_merged hd hp K H c ε D lam δ i hi) mB ω₂ hδ
  · have hπ : adjacentCoarseFamily hd hp K H c ε D lam δ i =
        rankCastRep K H c ε D (adjacentMerge_uniform_size_single hd hp i hi).symm
          (lam (adjacentLabel hd hp i)) := by
      unfold adjacentCoarseFamily
      rw [dite_eq_right_of_eq_false (eq_false hi)]
    obtain ⟨ω', hω'⟩ := exists_centralCharacter_rankCastRep K H c ε D
      (adjacentMerge_uniform_size_single hd hp i hi).symm (lam (adjacentLabel hd hp i))
      (hlamω _)
    have hirr := rankCastRep_isIrreducible K H c ε D
      (adjacentMerge_uniform_size_single hd hp i hi).symm (lam (adjacentLabel hd hp i))
      (hlam _)
    rw [← hπ] at hω' hirr
    exact ⟨ω', isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape K hn H c ε D hA
      ((Bc).positive i) ((Sc) i) (adjacentRefinement_eq_oneBlockShape hd hp i hi) (mᵢ i) (hmᵢ i)
      (adjacentRefinement_length_pos hd hp i) _ _
      (heq_nested_adjacent_single hd hp K H c ε D lam δ i hi) hirr ω' hω'⟩

end Inner

end Langlands.KazhdanPatterson
