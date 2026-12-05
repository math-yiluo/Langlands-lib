import Langlands.Covering.KazhdanPatterson.KPSegmentSocleFullWord
import Langlands.Covering.KazhdanPatterson.KPAdjacentCoarseFamily
import Langlands.Covering.KazhdanPatterson.KPDivisibleJacquetDetection

/-!
# Two-block splits of a segment and their uniform refinement

For a segment `Θ = [a, b]_ρ` with `ρ` on the cover of `GL_{r₀}` and a decomposition
`b - a + 1 = l₁ + l₂` of its number of positions, the two-block shape `(l₁ r₀, l₂ r₀)` of
`deg Θ` is refined by the uniform shapes `(r₀, …, r₀)` of its two blocks, and the flattened
refinement is the uniform shape of `Θ`. The two blocks carry the segments with the base, rank
and step of `Θ`, starting at `a` with `l₁` positions and at `a + l₁` with `l₂` positions
(`KPSegment.reposition`). This module records the shapes, the members read along the
refinement, and the inner tensor hypothesis of the refined-cover results for two block
representations whose uniform Jacquet modules are metaplectic tensor products of these members.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)
open Classification.SegmentSocleJacquetReduction (eq_uniform_of_size_eq uniformRefinement)

attribute [local instance] trivialCoefficientAction

section Shapes

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A]
  {σ : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A}
  {D : ∀ r : ℕ, LocalSplitData (projection (σ r))} {ε : FaithfulCoefficientCharacter A}
  (Θ : KPSegment.{uF, uA, uV} σ D ε)

/-- The segment with the base `ρ`, the rank and the step of `Θ`, the start `a` and `l`
positions. -/
def KPSegment.reposition (a : ℤ) (l : ℕ) (hl : 0 < l) : KPSegment.{uF, uA, uV} σ D ε where
  rank := Θ.rank
  rank_pos := Θ.rank_pos
  base := Θ.base
  exponent := Θ.exponent
  start := a
  length := l
  length_pos := hl

/-- A segment with the start of `Θ` has the members of `Θ` at the same indices. -/
theorem KPSegment.reposition_start_member (l : ℕ) (hl : 0 < l) (i : ℕ) :
    (Θ.reposition Θ.start l hl).member i = Θ.member i := rfl

/-- A segment starting `l₁` positions after `Θ` has at the index `i` the member of `Θ` at the
index `l₁ + i`. -/
theorem KPSegment.reposition_shift_member (l₁ l : ℕ) (hl : 0 < l) (i : ℕ) :
    (Θ.reposition (Θ.start + l₁) l hl).member i = Θ.member (l₁ + i) := by
  have h : Θ.exponent * (((Θ.start + (l₁ : ℤ) : ℤ) : ℝ) + (i : ℝ)) =
      Θ.exponent * ((Θ.start : ℝ) + ((l₁ + i : ℕ) : ℝ)) := by
    push_cast
    ring
  simp only [KPSegment.member, KPSegment.reposition]
  rw [h]
  rfl

variable (l₁ l₂ : ℕ) (h₁ : 0 < l₁) (h₂ : 0 < l₂) (hl : l₁ + l₂ = Θ.length)

include hl in
/-- The block sizes `l₁ r₀` and `l₂ r₀` add up to `deg Θ`. -/
theorem KPSegment.split_degree_add : l₁ * Θ.rank + l₂ * Θ.rank = Θ.degree := by
  rw [← Nat.add_mul, hl]

/-- The two-block shape `(l₁ r₀, l₂ r₀)` of `deg Θ`, for `l₁ + l₂ = b - a + 1`. -/
def KPSegment.splitShape : BlockShape Θ.degree :=
  BlockShape.ofPair (l₁ * Θ.rank) (l₂ * Θ.rank) (Nat.mul_pos h₁ Θ.rank_pos)
    (Nat.mul_pos h₂ Θ.rank_pos) (Θ.split_degree_add l₁ l₂ hl)

/-- The two block sizes of `Θ.splitShape` are `l₁ r₀` and `l₂ r₀`. -/
theorem KPSegment.splitShape_size_eq (j : Fin (Θ.splitShape l₁ l₂ h₁ h₂ hl).length) :
    (Θ.splitShape l₁ l₂ h₁ h₂ hl).size j = ![l₁, l₂] j * Θ.rank := by
  obtain ⟨j, hj⟩ := j
  change j < 2 at hj
  interval_cases j <;> rfl

/-- The refinement of the two blocks of `Θ.splitShape` into `l₁` and `l₂` blocks of size `r₀`. -/
def KPSegment.splitRefinement : BlockRefinement (Θ.splitShape l₁ l₂ h₁ h₂ hl) :=
  uniformRefinement Θ.rank_pos (Θ.splitShape l₁ l₂ h₁ h₂ hl) ![l₁, l₂]
    (Θ.splitShape_size_eq l₁ l₂ h₁ h₂ hl)

/-- Flattening the refinement of the split gives the uniform shape of `Θ`. -/
theorem KPSegment.splitRefinement_flatten :
    (Θ.splitShape l₁ l₂ h₁ h₂ hl).flatten (Θ.splitRefinement l₁ l₂ h₁ h₂ hl) = Θ.shape :=
  eq_uniform_of_size_eq Θ.rank_pos _ fun _ => rfl

/-- The cuts of the split are cuts of the uniform shape. -/
theorem KPSegment.splitShape_cuts_subset :
    (Θ.splitShape l₁ l₂ h₁ h₂ hl).cuts ⊆ Θ.shape.cuts := by
  have h := Aubert.cuts_subset_flatten (Θ.splitShape l₁ l₂ h₁ h₂ hl)
    (Θ.splitRefinement l₁ l₂ h₁ h₂ hl)
  rwa [Θ.splitRefinement_flatten l₁ l₂ h₁ h₂ hl] at h

/-- The uniform root subset of `Θ` is contained in the root subset of the split. -/
theorem KPSegment.splitShape_roots_subset :
    BlockShape.leviRootSubsetEquiv Θ.degree Θ.shape ⊆
      BlockShape.leviRootSubsetEquiv Θ.degree (Θ.splitShape l₁ l₂ h₁ h₂ hl) :=
  kpUniformShape_roots_subset_of_dvd Θ.rank_pos (Θ.splitShape l₁ l₂ h₁ h₂ hl) fun j => by
    rw [Θ.splitShape_size_eq l₁ l₂ h₁ h₂ hl j]
    exact Dvd.intro_left _ rfl

/-- The flattened index of the `j`th block of the first block of the split is `j`. -/
theorem KPSegment.splitRefinement_index_zero
    (j : Fin ((Θ.splitRefinement l₁ l₂ h₁ h₂ hl) ⟨0, Nat.two_pos⟩).length) :
    ((Θ.splitShape l₁ l₂ h₁ h₂ hl).flattenBlockEquiv (Θ.splitRefinement l₁ l₂ h₁ h₂ hl)
      ⟨⟨0, Nat.two_pos⟩, j⟩).val = j.val := by
  show (finSigmaFinEquiv _ : ℕ) = _
  rw [finSigmaFinEquiv_apply, Fin.sum_univ_zero, Nat.zero_add]

/-- The flattened index of the `j`th block of the second block of the split is `l₁ + j`. -/
theorem KPSegment.splitRefinement_index_one
    (j : Fin ((Θ.splitRefinement l₁ l₂ h₁ h₂ hl) ⟨1, Nat.one_lt_two⟩).length) :
    ((Θ.splitShape l₁ l₂ h₁ h₂ hl).flattenBlockEquiv (Θ.splitRefinement l₁ l₂ h₁ h₂ hl)
      ⟨⟨1, Nat.one_lt_two⟩, j⟩).val = l₁ + j.val := by
  show (finSigmaFinEquiv _ : ℕ) = _
  rw [finSigmaFinEquiv_apply, Fin.sum_univ_one]
  rfl

end Shapes

section Families

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (Θ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
  (l₁ l₂ : ℕ) (h₁ : 0 < l₁) (h₂ : 0 < l₂) (hl : l₁ + l₂ = Θ.length)

/-- The members of `Θ` on the blocks of the flattened refinement of the split, in order. -/
def KPSegment.splitFineFamily :
    ∀ k : Fin ((Θ.splitShape l₁ l₂ h₁ h₂ hl).flatten (Θ.splitRefinement l₁ l₂ h₁ h₂ hl)).length,
      KPFamilyRep K H c ε D
        (((Θ.splitShape l₁ l₂ h₁ h₂ hl).flatten (Θ.splitRefinement l₁ l₂ h₁ h₂ hl)).size k) :=
  fun k => Θ.member k.val

/-- The family of the flattened refinement is the family of members of `Θ`. -/
theorem KPSegment.heq_splitFineFamily :
    HEq (Θ.splitFineFamily K H c ε D l₁ l₂ h₁ h₂ hl) Θ.factors := by
  have key : ∀ (C : BlockShape Θ.degree) (hC : C = Θ.shape)
      (β : ∀ k : Fin C.length, KPFamilyRep K H c ε D (C.size k)),
      (∀ k, HEq (β k) (Θ.member k.val)) → HEq β Θ.factors := by
    intro C hC β hβ
    subst hC
    exact heq_of_eq (funext fun k => eq_of_heq (hβ k))
  exact key _ (Θ.splitRefinement_flatten l₁ l₂ h₁ h₂ hl) _ fun _ => HEq.rfl

/-- On the first block of the split, the nested fine family is the family of members of `Θ`
starting at the index `0`. -/
theorem KPSegment.heq_nested_splitFineFamily_zero
    (j : Fin ((Θ.splitRefinement l₁ l₂ h₁ h₂ hl) ⟨0, Nat.two_pos⟩).length) :
    HEq (nestedRankRep (Θ.splitShape l₁ l₂ h₁ h₂ hl) (Θ.splitRefinement l₁ l₂ h₁ h₂ hl) K H c ε D
      (Θ.splitFineFamily K H c ε D l₁ l₂ h₁ h₂ hl) ⟨0, Nat.two_pos⟩ j) (Θ.member j.val) := by
  refine (heq_nestedRankRep K H c ε D _ _ _ _ j).trans (heq_of_eq ?_)
  exact congrArg Θ.member (Θ.splitRefinement_index_zero l₁ l₂ h₁ h₂ hl j)

/-- On the second block of the split, the nested fine family is the family of members of `Θ`
starting at the index `l₁`. -/
theorem KPSegment.heq_nested_splitFineFamily_one
    (j : Fin ((Θ.splitRefinement l₁ l₂ h₁ h₂ hl) ⟨1, Nat.one_lt_two⟩).length) :
    HEq (nestedRankRep (Θ.splitShape l₁ l₂ h₁ h₂ hl) (Θ.splitRefinement l₁ l₂ h₁ h₂ hl) K H c ε D
      (Θ.splitFineFamily K H c ε D l₁ l₂ h₁ h₂ hl) ⟨1, Nat.one_lt_two⟩ j)
      (Θ.member (l₁ + j.val)) := by
  refine (heq_nestedRankRep K H c ε D _ _ _ _ j).trans (heq_of_eq ?_)
  exact congrArg Θ.member (Θ.splitRefinement_index_one l₁ l₂ h₁ h₂ hl j)

end Families

section Inner

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Transport of the full-word formula of a segment `Θ'` to a shape, a family and a
representation heterogeneously equal to `Θ'.shape`, the members of `Θ'` and a representation
`Z'` of the cover of `deg Θ'`, for any comparison: the normalized Jacquet module is a metaplectic
tensor product for some character of the centre. -/
theorem KPSegment.exists_tensor_of_heq
    (Θ' : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    {s : ℕ} (hs : s = Θ'.degree) (S' : BlockShape s) (hS' : HEq S' Θ'.shape)
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle S' (fun j => K (S'.size j)) H c)
      (G s) (MonoidHom.id (rootsOfUnity n F)) (S'.leviEmbedding F))
    (hpos : 0 < S'.length)
    (α' : ∀ j : Fin S'.length, KPFamilyRep K H c ε D (S'.size j))
    (hα' : ∀ j, HEq (α' j) (Θ'.member j.val))
    (π' : KPFamilyRep K H c ε D s)
    (Z' : letI := (D Θ'.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Θ'.degree)) ε)
    (hπ' : HEq π' Z')
    (ω' : Subgroup.center (G Θ'.degree).Extension →* ℂˣ)
    (hfull : ∀ m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle Θ'.shape (fun i => K (Θ'.shape.size i)) H c) (G Θ'.degree)
        (MonoidHom.id (rootsOfUnity n F)) (Θ'.shape.leviEmbedding F),
      IsGenuineMetaplecticTensorProduct Θ'.shape n (G Θ'.degree) hn (D Θ'.degree) ε
        (fun i => K (Θ'.shape.size i)) H c m hA (fun i => D (Θ'.shape.size i)) Θ'.length_pos
        Θ'.factors ω'
        (letI := (D Θ'.degree).topology;
          (kpNormalizedJacquet (G Θ'.degree) (D Θ'.degree) hn ε Θ'.shape).obj Z')) :
    ∃ ω'' : Subgroup.center (G s).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct S' n (G s) hn (D s) ε (fun j => K (S'.size j)) H c m' hA
        (fun j => D (S'.size j)) hpos α' ω''
        (letI := (D s).topology; (kpNormalizedJacquet (G s) (D s) hn ε S').obj π') := by
  subst hs
  obtain rfl := eq_of_heq hS'
  have hα : α' = Θ'.factors := funext fun j => eq_of_heq (hα' j)
  subst hα
  obtain rfl := eq_of_heq hπ'
  exact ⟨ω', hfull m'⟩

variable (Θ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
  (l₁ l₂ : ℕ) (h₁ : 0 < l₁) (h₂ : 0 < l₂) (hl : l₁ + l₂ = Θ.length)

local notation "B" => Θ.splitShape l₁ l₂ h₁ h₂ hl
local notation "S" => Θ.splitRefinement l₁ l₂ h₁ h₂ hl
local notation "Θ₁" => Θ.reposition Θ.start l₁ h₁
local notation "Θ₂" => Θ.reposition (Θ.start + l₁) l₂ h₂

/-- The inner tensor hypothesis of the refined-cover results for the split of `Θ`: if the
normalized uniform Jacquet modules of `Z₁` and `Z₂` are metaplectic tensor products of the
members of the two subsegments for every comparison, then in each block of the split the
normalized Jacquet module along the refinement is a metaplectic tensor product of the nested
fine family, for any comparison and some character of the centre. -/
theorem KPSegment.exists_split_inner_tensor
    (ω₁ : Subgroup.center (G (Θ₁).degree).Extension →* ℂˣ)
    (ω₂ : Subgroup.center (G (Θ₂).degree).Extension →* ℂˣ)
    (Z₁ : letI := (D (Θ₁).degree).topology;
      GenuineSmoothRep.{u, u, u} (inl (G (Θ₁).degree)) ε)
    (Z₂ : letI := (D (Θ₂).degree).topology;
      GenuineSmoothRep.{u, u, u} (inl (G (Θ₂).degree)) ε)
    (hZ₁ : ∀ m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle (Θ₁).shape (fun i => K ((Θ₁).shape.size i)) H c) (G (Θ₁).degree)
        (MonoidHom.id (rootsOfUnity n F)) ((Θ₁).shape.leviEmbedding F),
      IsGenuineMetaplecticTensorProduct (Θ₁).shape n (G (Θ₁).degree) hn (D (Θ₁).degree) ε
        (fun i => K ((Θ₁).shape.size i)) H c m hA (fun i => D ((Θ₁).shape.size i))
        (Θ₁).length_pos (Θ₁).factors ω₁
        (letI := (D (Θ₁).degree).topology;
          (kpNormalizedJacquet (G (Θ₁).degree) (D (Θ₁).degree) hn ε (Θ₁).shape).obj Z₁))
    (hZ₂ : ∀ m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle (Θ₂).shape (fun i => K ((Θ₂).shape.size i)) H c) (G (Θ₂).degree)
        (MonoidHom.id (rootsOfUnity n F)) ((Θ₂).shape.leviEmbedding F),
      IsGenuineMetaplecticTensorProduct (Θ₂).shape n (G (Θ₂).degree) hn (D (Θ₂).degree) ε
        (fun i => K ((Θ₂).shape.size i)) H c m hA (fun i => D ((Θ₂).shape.size i))
        (Θ₂).length_pos (Θ₂).factors ω₂
        (letI := (D (Θ₂).degree).topology;
          (kpNormalizedJacquet (G (Θ₂).degree) (D (Θ₂).degree) hn ε (Θ₂).shape).obj Z₂))
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
      (blockLeviCocycle ((S) i) (fun j => K (((S) i).size j)) H c) (G ((B).size i))
      (MonoidHom.id (rootsOfUnity n F)) (((S) i).leviEmbedding F))
    (hS : ∀ i, 0 < ((S) i).length) :
    ∀ i, ∃ ω'' : Subgroup.center (G ((B).size i)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct ((S) i) n (G ((B).size i)) hn (D ((B).size i)) ε
        (fun j => K (((S) i).size j)) H c (mᵢ i) hA (fun j => D (((S) i).size j)) (hS i)
        (nestedRankRep (B) (S) K H c ε D (Θ.splitFineFamily K H c ε D l₁ l₂ h₁ h₂ hl) i) ω''
        (letI := (D ((B).size i)).topology;
          (kpNormalizedJacquet (G ((B).size i)) (D ((B).size i)) hn ε ((S) i)).obj
            (blockPairFamily (T := fun s => letI := (D s).topology;
                GenuineSmoothRep.{u, u, u} (inl (G s)) ε)
              (Θ₁).degree_pos (Θ₂).degree_pos (Θ.split_degree_add l₁ l₂ hl) Z₁ Z₂ i)) := by
  intro i
  obtain ⟨i, hi⟩ := i
  change i < 2 at hi
  interval_cases i
  · exact KPSegment.exists_tensor_of_heq hn hA K H c ε D (Θ₁) rfl _ HEq.rfl _ _ _
      (Θ.heq_nested_splitFineFamily_zero K H c ε D l₁ l₂ h₁ h₂ hl) _ Z₁ HEq.rfl ω₁ hZ₁
  · exact KPSegment.exists_tensor_of_heq hn hA K H c ε D (Θ₂) rfl _ HEq.rfl _ _ _
      (fun j => (Θ.heq_nested_splitFineFamily_one K H c ε D l₁ l₂ h₁ h₂ hl j).trans
        (heq_of_eq (Θ.reposition_shift_member l₁ l₂ h₂ j).symm)) _ Z₂ HEq.rfl ω₂ hZ₂

end Inner

end Langlands.KazhdanPatterson
