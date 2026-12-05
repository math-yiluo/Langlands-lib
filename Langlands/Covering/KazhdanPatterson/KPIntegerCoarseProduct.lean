import Langlands.Covering.KazhdanPatterson.KPComparisonWordFamily
import Langlands.Covering.KazhdanPatterson.KPIntegerComparisonSocle
import Langlands.Covering.KazhdanPatterson.KPAdjacentCoarseFamily
import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Covering.KazhdanPatterson.RefinedCoverFirstAdjunction
import Langlands.Covering.KazhdanPatterson.KPUnitarizableSocle
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Representation.Unitary.Restriction
import Langlands.Group.GL.AdjacentMergeShape

/-! # The two-block shape `(k r, 2 r)` refined into `k + 2` blocks of size `r` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section Shapes

variable {k r : ℕ} (hk : 0 < k) (h : 0 < r)

/-- The two-block shape `(k r, 2 r)` of `GL_{(k + 2) r}`. -/
def kpIntegerCoarseShape : BlockShape ((k + 2) * r) :=
  BlockShape.ofPair (k * r) (2 * r) (Nat.mul_pos hk h) (Nat.mul_pos two_pos h) (by ring)

/-- The refinement of the two blocks of `kpIntegerCoarseShape` into the uniform shapes with `k`
and with `2` blocks of size `r`. -/
def kpIntegerCoarseRefinement : BlockRefinement (kpIntegerCoarseShape hk h) :=
  blockPairFamily (T := BlockShape) (Nat.mul_pos hk h) (Nat.mul_pos two_pos h) (by ring)
    (BlockShape.uniform k r h) (BlockShape.uniform 2 r h)

theorem kpIntegerCoarseRefinement_length_pos (i : Fin (kpIntegerCoarseShape hk h).length) :
    0 < (kpIntegerCoarseRefinement hk h i).length := by
  obtain ⟨_ | _ | j, hj⟩ := i
  · exact hk
  · exact two_pos
  · exact absurd hj (by change ¬ j + 1 + 1 < 2; omega)

theorem kpIntegerCoarseRefinement_size (i : Fin (kpIntegerCoarseShape hk h).length)
    (l : Fin (kpIntegerCoarseRefinement hk h i).length) :
    (kpIntegerCoarseRefinement hk h i).size l = r := by
  obtain ⟨_ | _ | j, hj⟩ := i
  · rfl
  · rfl
  · exact absurd hj (by change ¬ j + 1 + 1 < 2; omega)

/-- The flattened refinement has `k + 2` blocks. -/
theorem kpIntegerCoarse_flatten_length :
    ((kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h)).length = k + 2 := by
  change ∑ i : Fin 2, (kpIntegerCoarseRefinement hk h i).length = k + 2
  rw [Fin.sum_univ_two]
  rfl

/-- Every block of the flattened refinement has size `r`. -/
theorem kpIntegerCoarse_flatten_size
    (j : Fin ((kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h)).length) :
    ((kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h)).size j = r :=
  kpIntegerCoarseRefinement_size hk h _ _

/-- Flattening the refinement gives the uniform shape with `k + 2` blocks of size `r`. -/
theorem kpIntegerCoarse_flatten_eq :
    (kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h) =
      BlockShape.uniform (k + 2) r h :=
  BlockShape.ext_of_size (kpIntegerCoarse_flatten_length hk h)
    (fun j => kpIntegerCoarse_flatten_size hk h j)

/-- The root set of the uniform Levi is contained in the root set of the coarse Levi. -/
theorem kpIntegerCoarse_roots_subset :
    BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h) ⊆
      BlockShape.leviRootSubsetEquiv ((k + 2) * r) (kpIntegerCoarseShape hk h) := by
  rw [← kpIntegerCoarse_flatten_eq hk h]
  exact leviRootSubsetEquiv_flatten_subset (B := kpIntegerCoarseShape hk h)
    (S := kpIntegerCoarseRefinement hk h)

end Shapes

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

include hA in
/-- A metaplectic tensor product on the uniform shape with `m` blocks of size `d`, transported to
any shape heterogeneously equal to it, for any comparison. -/
theorem exists_isGenuineMetaplecticTensorProduct_of_heq_uniform {m d : ℕ} (hd : 0 < d)
    (hm : 0 < m) {s : ℕ} (hs : s = m * d)
    (S' : BlockShape s) (hS' : HEq S' (BlockShape.uniform m d hd))
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle S' (fun j => K (S'.size j)) H c)
      ((K s).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (S'.leviEmbedding F))
    (hpos : 0 < S'.length)
    (α' : ∀ j : Fin S'.length, KPFamilyRep K H c ε D (S'.size j))
    (ρ' : ∀ j : Fin (BlockShape.uniform m d hd).length,
      KPFamilyRep K H c ε D ((BlockShape.uniform m d hd).size j))
    (hα' : HEq α' ρ') (π' : KPFamilyRep K H c ε D s) (δ : KPFamilyRep K H c ε D (m * d))
    (hπ' : HEq π' δ)
    (mB : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform m d hd)
        (fun i => K ((BlockShape.uniform m d hd).size i)) H c)
      ((K (m * d)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((BlockShape.uniform m d hd).leviEmbedding F))
    (ω : Subgroup.center ((K (m * d)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hδ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform m d hd) n
      ((K (m * d)).pointwiseMul (determinantTwist H c)) hn (D (m * d)) ε
      (fun i => K ((BlockShape.uniform m d hd).size i)) H c mB hA
      (fun i => D ((BlockShape.uniform m d hd).size i)) hm ρ' ω
      ((kpNormalizedJacquet ((K (m * d)).pointwiseMul (determinantTwist H c)) (D (m * d)) hn ε
        (BlockShape.uniform m d hd)).obj δ)) :
    ∃ ω' : Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct S' n ((K s).pointwiseMul (determinantTwist H c)) hn (D s) ε
        (fun j => K (S'.size j)) H c m' hA (fun j => D (S'.size j)) hpos α' ω'
        ((kpNormalizedJacquet ((K s).pointwiseMul (determinantTwist H c)) (D s) hn ε S').obj
          π') := by
  subst hs
  obtain rfl := eq_of_heq hS'
  obtain rfl := eq_of_heq hα'
  obtain rfl := eq_of_heq hπ'
  exact ⟨ω, (isGenuineMetaplecticTensorProduct_iff_of_comparison (BlockShape.uniform m d hd) n
    ((K (m * d)).pointwiseMul (determinantTwist H c)) hn (D (m * d)) ε
    (fun i => K ((BlockShape.uniform m d hd).size i)) H c m' mB hA
    (fun i => D ((BlockShape.uniform m d hd).size i)) hpos α' ω _).mpr hδ⟩

end Transport

section Genuine

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B
local notation "Ind" => Functor.obj (kpLeviInduction σ D hn (Finset.subset_univ I))

/-- The inverse of an isomorphism undoes its forward map on vectors. -/
private theorem iso_hom_inv_apply {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0, u, u} ℂ G} (e : X ≅ Y) (y : Y) :
    SmoothRep.hom e.hom (SmoothRep.hom e.inv y) = y := by
  change SmoothRep.hom (e.inv ≫ e.hom) y = y
  rw [e.inv_hom_id]
  rfl

set_option maxHeartbeats 800000 in
/-- **Genuine representations from subrepresentations of a uniform induction.** Let `τ` be a
genuine representation of the uniform covered Levi with `m` blocks of size `d`, and let `V` be an
irreducible smooth representation of the whole covered standard Levi with an injective
intertwiner into the induction of the transport of `τ`. Then `V` is the pullback of an
irreducible admissible genuine representation `π` of the cover, which is unitarizable if `V`
is. -/
theorem exists_genuine_of_injective_uniformInduction
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; V.IsIrreducible)
    (ι : letI := D.topology;
      V ⟶ Ind (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj))
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι)) :
    ∃ π : KPGenuineSmoothRep.{u, u} σ D.topology ε,
      (letI := D.topology; π.obj.IsIrreducible) ∧ (letI := D.topology; π.obj.IsAdmissible) ∧
        (letI := D.topology;
          IsUnitarizable V.representation → IsUnitarizable π.obj.representation) ∧
        Nonempty (letI := D.topology; SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj ≅ V) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hU := kpRootShape_leviRootSubsetEquiv (m * d) B
  let E1 := kpShapeLeviEquiv σ D I hU
  let A := SmoothRep.pullback E1 τ.obj
  let P := (kpNormalizedInduction σ D hn ε B).obj τ
  let wh := kpWholeLeviEquiv σ D
  let hPV : SmoothRep.pullback wh P.obj ≅ Ind A :=
    kpNormalizedInductionShapeIso σ D hn ε I hU τ
  have hP_act : ∀ (g : σ.Extension) (w : Ind A),
      (Ind A).representation (wh.symm g) w =
        SmoothRep.hom hPV.hom (P.obj.representation g (SmoothRep.hom hPV.inv w)) := by
    intro g w
    conv_lhs => rw [← iso_hom_inv_apply hPV w]
    rw [← Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom hPV.hom)]
    change SmoothRep.hom hPV.hom (P.obj.representation (wh (wh.symm g)) _) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hV_scalar : ∀ (g : σ.Extension) (a : ℂ),
      (∀ w : P.obj, P.obj.representation g w = a • w) →
      ∀ v : V, V.representation (wh.symm g) v = a • v := by
    intro g a hg v
    apply hι
    rw [Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom ι), hP_act]
    refine (congrArg (SmoothRep.hom hPV.hom) (hg _)).trans ?_
    rw [map_smul]
    exact (map_smul (SmoothRep.hom hPV.hom) a _).trans
      (congrArg (a • ·) (iso_hom_inv_apply hPV _))
  have hgen : ∀ (b : rootsOfUnity n F) (v : V),
      V.representation (wh.symm (inl σ b)) v = (ε.val b : ℂ) • v :=
    fun b => hV_scalar _ _ (fun w => P.property b w)
  refine ⟨kpWholeLeviGenuineRep σ D ε V hgen, (smoothPullback_isIrreducible_iff wh.symm V).mpr hV,
    isAdmissible_comp_continuousMulEquiv V.representation wh.symm
      (kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory Finset.univ V hV),
    fun hu => ?_, ⟨kpWholeLeviGenuineRepIso σ D ε V hgen⟩⟩
  change IsUnitarizable (V.representation.comp wh.symm.toMonoidHom)
  exact hu.comp _

end Genuine

section KPFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0

variable {k r : ℕ} (hk : 0 < k) (h : 0 < r)

omit [NeZero n] in
/-- The integer comparison word `ρ ν ^ (s x)` for the labels `x = k, k - 1, …, 1, k + 1, 0`
(`comparisonWordFamily` with `a = k + 1`, read through `reducibilityComparisonReorder k`), on the
blocks of the flattened refinement of `kpIntegerCoarseShape`. -/
def kpIntegerFineFamily (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ)
    (j : Fin ((kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h)).length) :
    KPFamilyRep (KK) H c ε D
      (((kpIntegerCoarseShape hk h).flatten (kpIntegerCoarseRefinement hk h)).size j) :=
  rankCastRep (KK) H c ε D (kpIntegerCoarse_flatten_size hk h j).symm
    (comparisonWordFamily H hn hA c hc ψ ε D ρ s k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k (Fin.cast (kpIntegerCoarse_flatten_length hk h) j)))

omit [NeZero n] in
/-- The fine family is the reordered integer comparison word. -/
theorem heq_kpIntegerFineFamily (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ) :
    HEq (kpIntegerFineFamily H hn hA c hc ψ ε D hk h ρ s)
      (fun j : Fin (BlockShape.uniform (k + 2) r h).length =>
        comparisonWordFamily H hn hA c hc ψ ε D ρ s k ((k : ℝ) + 1)
          (reducibilityComparisonReorder k j)) := by
  apply Function.hfunext (congrArg Fin (kpIntegerCoarse_flatten_length hk h))
  intro a a' haa'
  have hv : (a : ℕ) = a' := (Fin.heq_ext_iff (kpIntegerCoarse_flatten_length hk h)).mp haa'
  refine (heq_rankCastRep (KK) H c ε D _ _).trans (heq_of_eq ?_)
  have ha : Fin.cast (kpIntegerCoarse_flatten_length hk h) a = a' := Fin.ext hv
  rw [ha]

/-- The flattened index of the block `j` of the inner refinement of the first coarse block is
`j`. -/
theorem kpIntegerCoarse_flattenIndex_zero
    (j : Fin (kpIntegerCoarseRefinement hk h ⟨0, Nat.zero_lt_two⟩).length) :
    ((kpIntegerCoarseShape hk h).flattenBlockEquiv (kpIntegerCoarseRefinement hk h)
      ⟨⟨0, Nat.zero_lt_two⟩, j⟩ : ℕ) = j := by
  change ((finSigmaFinEquiv (⟨⟨0, Nat.zero_lt_two⟩, j⟩ :
    (i : Fin (kpIntegerCoarseShape hk h).length) ×
      Fin (kpIntegerCoarseRefinement hk h i).length)) : ℕ) = j
  rw [finSigmaFinEquiv_apply]
  change (∑ i : Fin 0, (kpIntegerCoarseRefinement hk h (Fin.castLE (Nat.zero_le _) i)).length) +
    (j : ℕ) = j
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]

/-- The flattened index of the block `j` of the inner refinement of the second coarse block is
`k + j`. -/
theorem kpIntegerCoarse_flattenIndex_one
    (j : Fin (kpIntegerCoarseRefinement hk h ⟨1, Nat.one_lt_two⟩).length) :
    ((kpIntegerCoarseShape hk h).flattenBlockEquiv (kpIntegerCoarseRefinement hk h)
      ⟨⟨1, Nat.one_lt_two⟩, j⟩ : ℕ) = k + j := by
  change ((finSigmaFinEquiv (⟨⟨1, Nat.one_lt_two⟩, j⟩ :
    (i : Fin (kpIntegerCoarseShape hk h).length) ×
      Fin (kpIntegerCoarseRefinement hk h i).length)) : ℕ) = k + j
  rw [finSigmaFinEquiv_apply]
  change (∑ i : Fin 1, (kpIntegerCoarseRefinement hk h
    (Fin.castLE (Nat.le_of_lt Nat.one_lt_two) i)).length) + (j : ℕ) = k + j
  rw [Fin.sum_univ_one]
  rfl

omit [NeZero n] in
/-- On the first coarse block, the nested fine family is the descending line
`ρ ν ^ (s k), ρ ν ^ (s k - s), …, ρ ν ^ s`. -/
theorem heq_nested_kpIntegerFineFamily_zero (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ) :
    HEq (nestedRankRep (kpIntegerCoarseShape hk h) (kpIntegerCoarseRefinement hk h) (KK) H c ε D
        (kpIntegerFineFamily H hn hA c hc ψ ε D hk h ρ s) ⟨0, Nat.zero_lt_two⟩)
      (fun j : Fin (BlockShape.uniform k r h).length =>
        kpLineTwist H hn hA c hc ψ ε D (s * (k : ℝ) - s * ((j : ℕ) : ℝ)) ρ) := by
  apply Function.hfunext rfl
  intro j j' hjj
  have hv : (j : ℕ) = j' := (Fin.heq_ext_iff rfl).mp hjj
  refine (heq_nestedRankRep (KK) H c ε D _ _ _ _ j).trans
    ((heq_rankCastRep (KK) H c ε D _ _).trans (heq_of_eq ?_))
  have hj' : (j' : ℕ) < k := j'.isLt
  have hidx : reducibilityComparisonReorder k
      (Fin.cast (kpIntegerCoarse_flatten_length hk h)
        ((kpIntegerCoarseShape hk h).flattenBlockEquiv (kpIntegerCoarseRefinement hk h)
          ⟨⟨0, Nat.zero_lt_two⟩, j⟩)) =
      reducibilityComparisonReorder k ⟨(j' : ℕ), by omega⟩ := by
    congr 1
    apply Fin.ext
    rw [Fin.val_cast, kpIntegerCoarse_flattenIndex_zero, hv]
  have hx : s * reducibilityComparisonWord k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k ⟨(j' : ℕ), by omega⟩) =
        s * (k : ℝ) - s * ((j' : ℕ) : ℝ) := by
    rw [reducibilityComparisonWord_reorder_of_lt _ hj']
    ring
  change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k (Fin.cast (kpIntegerCoarse_flatten_length hk h)
        ((kpIntegerCoarseShape hk h).flattenBlockEquiv (kpIntegerCoarseRefinement hk h)
          ⟨⟨0, Nat.zero_lt_two⟩, j⟩)))) ρ = _
  rw [hidx, hx]

omit [NeZero n] in
/-- On the second coarse block, the nested fine family is the pair
`ρ ν ^ (s (k + 1)), ρ ν ^ 0`. -/
theorem heq_nested_kpIntegerFineFamily_one (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ) :
    HEq (nestedRankRep (kpIntegerCoarseShape hk h) (kpIntegerCoarseRefinement hk h) (KK) H c ε D
        (kpIntegerFineFamily H hn hA c hc ψ ε D hk h ρ s) ⟨1, Nat.one_lt_two⟩)
      (fun j : Fin (BlockShape.uniform 2 r h).length =>
        kpLineTwist H hn hA c hc ψ ε D
          (s * ((k : ℝ) + 1) - s * ((k : ℝ) + 1) * ((j : ℕ) : ℝ)) ρ) := by
  apply Function.hfunext rfl
  intro j j' hjj
  have hv : (j : ℕ) = j' := (Fin.heq_ext_iff rfl).mp hjj
  refine (heq_nestedRankRep (KK) H c ε D _ _ _ _ j).trans
    ((heq_rankCastRep (KK) H c ε D _ _).trans (heq_of_eq ?_))
  have hj' : (j' : ℕ) < 2 := j'.isLt
  have hidx : reducibilityComparisonReorder k
      (Fin.cast (kpIntegerCoarse_flatten_length hk h)
        ((kpIntegerCoarseShape hk h).flattenBlockEquiv (kpIntegerCoarseRefinement hk h)
          ⟨⟨1, Nat.one_lt_two⟩, j⟩)) =
      reducibilityComparisonReorder k ⟨k + (j' : ℕ), by omega⟩ := by
    congr 1
    apply Fin.ext
    rw [Fin.val_cast, kpIntegerCoarse_flattenIndex_one, hv]
  have hx : ∀ (q : ℕ) (hq : q < 2), s * reducibilityComparisonWord k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k ⟨k + q, by omega⟩) =
        s * ((k : ℝ) + 1) - s * ((k : ℝ) + 1) * (q : ℝ) := by
    intro q hq
    obtain _ | _ | q := q
    · have h0 : reducibilityComparisonReorder k ⟨k + 0, by omega⟩ = 0 :=
        reducibilityComparisonReorder_apply_self k
      rw [h0, reducibilityComparisonWord_zero]
      push_cast
      ring
    · have h1 : reducibilityComparisonReorder k ⟨k + (0 + 1), by omega⟩ = Fin.last (k + 1) :=
        reducibilityComparisonReorder_apply_last k
      rw [h1, reducibilityComparisonWord_last]
      push_cast
      ring
    · exact absurd hq (by omega)
  change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k ((k : ℝ) + 1)
      (reducibilityComparisonReorder k (Fin.cast (kpIntegerCoarse_flatten_length hk h)
        ((kpIntegerCoarseShape hk h).flattenBlockEquiv (kpIntegerCoarseRefinement hk h)
          ⟨⟨1, Nat.one_lt_two⟩, j⟩)))) ρ = _
  rw [hidx, hx _ hj']

end KPFamily

end Langlands.KazhdanPatterson
