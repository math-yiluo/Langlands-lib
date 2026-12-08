import Langlands.Global.GeneralLinearAdjacentSwapLevi
import Langlands.Automorphic.BlockShapeSingleCutLeviQuotient
import Langlands.Global.AdelicSubgroupNormalizedHaarTransport
import Langlands.Global.RankinSelberg.DualExpansionRectMeasure

/-! # Matrix coordinates on the Levi part of an adjacent block merge

For a block shape `C` of `GL_N` and two adjacent blocks `j`, `j + 1` of sizes `b` and `a`, the
elements of the radical of `C` that lie in the Levi subgroup of the merged shape
`C.adjacentMerge j h` are the matrices `[[1, X], [0, 1]]` of the merged block, with
`X ∈ M_{b×a}`, embedded block diagonally. This module identifies the Haar measure of these adelic
points that gives the rational quotient mass one with the measure `rectangleMeasure F b a` on
`M_{b×a}(𝔸)`, and rewrites the elementary intertwining integral of an adjacent block swap as an
integral over `M_{b×a}(𝔸)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open Langlands.GeneralLinear (BlockShape twoBlockWeight)
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic (standardBlockWeight oneCutWeight blockShapeSingleCut
  blockShapeSingleEmbedding singleCutLeviAdelicEquiv singleCutLeviAdelicEquiv_val
  singleCutLeviAdelicEquiv_mem_rationalSubgroup_iff standardBlockWeight_eq_blockShapeWeight
  blockShapeSingleCut_notMem)
open Langlands.Global.AdelicSubgroupPoints

section Transport

variable (F : Type u) [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (U : SubgroupFunctor G) (V : SubgroupFunctor H)
  [hU : IsClosed (adelicPoints F G U : Set (AdelicGroupPoints F G))]
  [hV : IsClosed (adelicPoints F H V : Set (AdelicGroupPoints F H))]

/-- A topological group isomorphism between closed adelic subgroups that matches their rational
subgroups carries the source `normalizedHaarMeasure` to the target `normalizedHaarMeasure`.
For finite positive Haar covolume these measures give the rational quotients mass one.
For infinite Haar covolume they are zero. -/
theorem measurePreserving_normalizedHaarMeasure_of_rational_iff
    (a : adelicPoints F G U ≃ₜ* adelicPoints F H V)
    (ha : ∀ x, a x ∈ rationalSubgroup F H V ↔ x ∈ rationalSubgroup F G U) :
    MeasurePreserving a (normalizedHaarMeasure F G U) (normalizedHaarMeasure F H V) := by
  let A := adelicPoints F G U
  let B := adelicPoints F H V
  let : LocallyCompactSpace A := hU.locallyCompactSpace
  let : LocallyCompactSpace B := hV.locallyCompactSpace
  let sourceHaar : Measure A := Measure.haar
  let targetHaar : Measure B := Measure.map a sourceHaar
  let : targetHaar.IsHaarMeasure := a.isHaarMeasure_map sourceHaar
  have hm : MeasurePreserving a sourceHaar targetHaar := ⟨a.continuous.measurable, rfl⟩
  let Γ := rationalSubgroup F G U
  let Λ := rationalSubgroup F H V
  let hΓ := isDiscrete_rationalSubgroup F G U
  let hΛ := isDiscrete_rationalSubgroup F H V
  have hq := LeftCosetSpace.measurePreserving_discreteQuotientMeasure a Γ Λ ha hΓ hΛ
    sourceHaar targetHaar hm
  have hv : targetHaar (LeftCosetSpace.fundamentalDomain Λ hΛ) =
      sourceHaar (LeftCosetSpace.fundamentalDomain Γ hΓ) := by
    have hmass := congrArg (fun M : Measure (LeftCosetSpace Λ) => M Set.univ) hq.map_eq
    rw [Measure.map_apply hq.measurable MeasurableSet.univ, Set.preimage_univ,
      LeftCosetSpace.discreteQuotientMeasure, LeftCosetSpace.discreteQuotientMeasure,
      LeftCosetSpace.quotientMeasure_univ, LeftCosetSpace.quotientMeasure_univ] at hmass
    exact hmass.symm
  refine ⟨hm.measurable, ?_⟩
  rw [← normalizedHaarMeasureFrom_eq F G U sourceHaar,
    ← normalizedHaarMeasureFrom_eq F H V targetHaar]
  change Measure.map a ((sourceHaar (LeftCosetSpace.fundamentalDomain Γ hΓ))⁻¹ • sourceHaar) =
    (targetHaar (LeftCosetSpace.fundamentalDomain Λ hΛ))⁻¹ • targetHaar
  rw [hv, Measure.map_smul _ hm.measurable.aemeasurable]

end Transport

section Weights

variable {N : ℕ} (C : BlockShape N) (j : ℕ) (h : j + 1 < C.length)

private theorem index_val' (i : Fin C.length) (x : Fin (C.size i)) :
    (C.index i x).val = (∑ k : Fin i.val, C.size (Fin.castLE i.isLt.le k)) + x.val := by
  change (Fin.cast C.sum_eq (finSigmaFinEquiv ⟨i, x⟩)).val = _
  rw [Fin.val_cast, finSigmaFinEquiv_apply]

private theorem standardBlockWeight_insert' {n : ℕ} {s : Finset (Fin (n - 1))}
    {c : Fin (n - 1)} (hc : c ∉ s) (x : Fin n) :
    standardBlockWeight (insert c s) x =
      standardBlockWeight s x - if c.val < x.val then 1 else 0 := by
  unfold standardBlockWeight
  rw [Finset.filter_insert]
  split_ifs with hx
  · rw [Finset.card_insert_of_notMem (fun h => hc (Finset.mem_filter.mp h).1)]
    push_cast
    omega
  · omega

/-- The merged block of `C.adjacentMerge j h` has size `b + a`, where `b` and `a` are the sizes of
the blocks `j` and `j + 1` of `C`. -/
theorem adjacentMerge_size_eq :
    C.size ⟨j, by omega⟩ + C.size ⟨j + 1, h⟩ =
      (C.adjacentMerge j h).size (C.adjacentMergeIndex j h) :=
  (C.adjacentMerge_size_merged j h).symm

/-- The position, inside the merged block of `C.adjacentMerge j h`, of the last coordinate of
block `j` of `C`: cutting the merged block after it gives back the blocks `j` and `j + 1`. -/
def adjacentMergeCut : Fin ((C.adjacentMerge j h).size (C.adjacentMergeIndex j h) - 1) :=
  ⟨C.size ⟨j, by omega⟩ - 1, by
    have h1 := C.positive ⟨j, by omega⟩
    have h2 := C.positive ⟨j + 1, h⟩
    rw [C.adjacentMerge_size_merged j h]
    omega⟩

/-- The two-block weight of the cut merged block is the weight of the two-block radical
`[[1, X], [0, 1]]` with `X` of size `b × a`. -/
theorem oneCutWeight_adjacentMergeCut :
    oneCutWeight (adjacentMergeCut C j h) = twoBlockWeight (adjacentMerge_size_eq C j h) := by
  funext k
  obtain ⟨s, rfl⟩ :=
    (finSumFinEquiv.trans (finCongr (adjacentMerge_size_eq C j h))).surjective k
  have h1 := C.positive ⟨j, by omega⟩
  cases s with
  | inl x =>
    rw [Langlands.GeneralLinear.twoBlockWeight_inl]
    have hx := x.isLt
    simp only [oneCutWeight, adjacentMergeCut, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSumFinEquiv_apply_left, Fin.val_castAdd]
    split_ifs <;> omega
  | inr x =>
    rw [Langlands.GeneralLinear.twoBlockWeight_inr]
    simp only [oneCutWeight, adjacentMergeCut, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
    split_ifs <;> omega

/-- The cut of the merged block is the last coordinate of block `j` of `C`. -/
private theorem adjacentMergeCut_val :
    (blockShapeSingleCut (C.adjacentMerge j h) (C.adjacentMergeIndex j h)
        (adjacentMergeCut C j h)).val =
      (C.index ⟨j, by omega⟩
        ⟨C.size ⟨j, by omega⟩ - 1, by have := C.positive ⟨j, by omega⟩; omega⟩).val := by
  let S := C.adjacentRefinement j h (C.adjacentMergeIndex j h)
  have hlen : 0 < S.length := by
    rw [show S.length = 2 from C.adjacentRefinement_length_merged j h]
    omega
  let k0 : Fin S.length := ⟨0, hlen⟩
  have hsize : S.size k0 = C.size ⟨j, by omega⟩ := by
    rw [C.adjacentRefinement_size_merged j h k0]
    rfl
  let x : Fin (S.size k0) := ⟨C.size ⟨j, by omega⟩ - 1, by
    rw [hsize]; have := C.positive ⟨j, by omega⟩; omega⟩
  have hx : S.index k0 x = ⟨C.size ⟨j, by omega⟩ - 1, by
      have := C.positive ⟨j, by omega⟩
      have := C.positive ⟨j + 1, h⟩
      rw [C.adjacentMerge_size_merged j h]
      omega⟩ := by
    apply Fin.ext
    rw [index_val' S]
    simp [k0, x]
  change ((C.adjacentMerge j h).index (C.adjacentMergeIndex j h) ⟨C.size ⟨j, by omega⟩ - 1, _⟩).val
    = _
  rw [← hx, C.adjacent_index j h]
  have hb : C.adjacentBlockEquiv j h ⟨C.adjacentMergeIndex j h, k0⟩ = ⟨j, by omega⟩ := by
    apply Fin.ext
    rw [BlockShape.adjacentBlockEquiv_val]
    simp [k0]
  have key : ∀ (i : Fin C.length), i = ⟨j, by omega⟩ → ∀ y : Fin (C.size i),
      y.val = C.size ⟨j, by omega⟩ - 1 →
      (C.index i y).val = (C.index ⟨j, by omega⟩
        ⟨C.size ⟨j, by omega⟩ - 1, by have := C.positive ⟨j, by omega⟩; omega⟩).val := by
    rintro i rfl y hy
    rw [show y = ⟨C.size ⟨j, by omega⟩ - 1, by have := C.positive ⟨j, by omega⟩; omega⟩ from
      Fin.ext hy]
  exact key _ hb _ (by simp [x])

/-- A coordinate of block `i` of `C` lies after the cut of the merged block exactly when
`j < i`. -/
theorem adjacentMergeCut_lt_index_iff (i : Fin C.length) (y : Fin (C.size i)) :
    (blockShapeSingleCut (C.adjacentMerge j h) (C.adjacentMergeIndex j h)
        (adjacentMergeCut C j h)).val < (C.index i y).val ↔ j < i.val := by
  rw [adjacentMergeCut_val]
  rcases lt_trichotomy i.val j with hij | hij | hij
  · have hlt := C.index_lt_index_of_block_lt (show i < ⟨j, by omega⟩ from hij) y
      ⟨C.size ⟨j, by omega⟩ - 1, by have := C.positive ⟨j, by omega⟩; omega⟩
    rw [Fin.lt_def] at hlt
    constructor
    · intro h'; omega
    · intro h'; omega
  · rcases i with ⟨i, hi⟩
    dsimp only at hij ⊢
    subst hij
    rw [index_val', index_val']
    dsimp only
    have := y.isLt
    constructor
    · intro h'; omega
    · intro h'; omega
  · have hlt := C.index_lt_index_of_block_lt (show (⟨j, by omega⟩ : Fin C.length) < i from hij)
      ⟨C.size ⟨j, by omega⟩ - 1, by have := C.positive ⟨j, by omega⟩; omega⟩ y
    rw [Fin.lt_def] at hlt
    constructor
    · intro _; exact hij
    · intro _; exact hlt

/-- The block weight of `C` is the standard weight of the cuts of the merged shape together with
the cut of the merged block. -/
theorem blockShapeWeight_eq_standardBlockWeight_insert :
    blockShapeWeight C = standardBlockWeight (insert
      (blockShapeSingleCut (C.adjacentMerge j h) (C.adjacentMergeIndex j h)
        (adjacentMergeCut C j h)) (C.adjacentMerge j h).cuts) := by
  funext k
  obtain ⟨i, y, rfl⟩ := exists_eq_index C k
  rw [standardBlockWeight_insert' (blockShapeSingleCut_notMem _ _ _),
    standardBlockWeight_eq_blockShapeWeight, blockShapeWeight_index,
    blockShapeWeight_adjacentMerge_index C j h i y]
  simp only [adjacentMergeCut_lt_index_iff C j h i y]
  split_ifs <;> omega

end Weights

section Integral

variable {F : Type u} [Field F] [NumberField F] {N : ℕ}

local notation "RF" => CommRingCat.of F
local notation "GLG" => groupScheme (Fin N) (CommRingCat.of F)

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) : Smooth (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  smoothStatement (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) : LocallyOfFiniteType (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  inferInstance

private local instance (d : ℕ) (e : Fin d → ℤ) :
    IsClosed (adelicPoints F (groupScheme (Fin d) (CommRingCat.of F))
      (blockUnipotent (Fin d) (CommRingCat.of F) e) :
        Set (AdelicGroupPoints F (groupScheme (Fin d) (CommRingCat.of F)))) :=
  GeneralLinearBlockSemidirect.isClosed_adelicPoints_blockUnipotent F e

private local instance (e m : Fin N → ℤ) :
    IsClosed (adelicPoints F GLG (leviUnipotent (Fin N) RF e m) :
      Set (AdelicGroupPoints F GLG)) :=
  GeneralLinearBlockSemidirect.isClosed_adelicPoints_leviUnipotent F e m

private local instance (r s : ℕ) : MeasurableSpace (Matrix (Fin r) (Fin s) (Adeles F)) := borel _

private local instance (r s : ℕ) : BorelSpace (Matrix (Fin r) (Fin s) (Adeles F)) := ⟨rfl⟩

set_option maxHeartbeats 600000 in
/-- Integration over a closed subgroup functor of `GL_d` equal to the two-block radical
`[[1, X], [0, 1]]`, `X ∈ M_{b×a}`, in matrix coordinates. -/
theorem integral_eq_rectangle_of_eq_twoBlock {b a d : ℕ} (hd : b + a = d)
    (V : SubgroupFunctor (groupScheme (Fin d) (CommRingCat.of F)))
    [IsClosed (adelicPoints F (groupScheme (Fin d) (CommRingCat.of F)) V :
      Set (AdelicGroupPoints F (groupScheme (Fin d) (CommRingCat.of F))))]
    (hV : V = GeneralLinearBlockUnipotent.subgroup F hd)
    (f : AdelicGroupPoints F (groupScheme (Fin d) (CommRingCat.of F)) → ℂ) :
    (∫ v : adelicPoints F (groupScheme (Fin d) (CommRingCat.of F)) V,
      f v.val ∂normalizedHaarMeasure F (groupScheme (Fin d) (CommRingCat.of F)) V) =
      ∫ X, f ((GeneralLinearBlockUnipotent.adelicCoordinates F hd).symm
        (Multiplicative.ofAdd X)).val ∂RankinSelbergGlobal.rectangleMeasure F b a := by
  subst V
  subst d
  let e := (RankinSelbergGlobal.Unfolding.rectHomeomorph F b a).toMeasurableEquiv
  let haar := GeneralLinearBlockUnipotent.normalizedBlockHaarMeasure F (rfl : b + a = b + a)
  calc
    _ = ∫ v, f ((e.symm (e v)).val) ∂haar := by
      simp [haar, GeneralLinearBlockUnipotent.normalizedBlockHaarMeasure]
    _ = ∫ X, f (e.symm X).val ∂Measure.map e haar := by
      symm
      exact integral_map_equiv e (fun X => f (e.symm X).val)
    _ = _ := by
      rw [RankinSelbergGlobal.Unfolding.rectangleMeasure_eq_map' F b a]
      rfl

section Merge

variable (C : BlockShape N) (j : ℕ) (h : j + 1 < C.length)

/-- **The Levi point of an adjacent merge.** For `X ∈ M_{b×a}(𝔸)`, with `b` and `a` the sizes of
the blocks `j` and `j + 1` of `C`, the adelic point of `GL_N` that is the two-block unipotent
matrix `[[1, X], [0, 1]]` of `GL_{b+a}(𝔸)` in the merged block of `C.adjacentMerge j h` and the
identity in its other blocks; that is, `1 + X` with `X` in the rows of block `j` and the columns
of block `j + 1` of `C`. -/
def adjacentMergeLeviPoint
    (X : Matrix (Fin (C.size ⟨j, by omega⟩)) (Fin (C.size ⟨j + 1, h⟩)) (Adeles F)) :
    AdelicGroupPoints F GLG :=
  (GeneralLinearGroupPoints.adelicEquiv F N).symm
    (blockShapeSingleEmbedding (C.adjacentMerge j h) (Adeles F) (C.adjacentMergeIndex j h)
      (Langlands.GeneralLinear.blockUnipotent (adjacentMerge_size_eq C j h) X))

set_option maxHeartbeats 1600000 in
/-- **Matrix coordinates on the Levi part of an adjacent merge.** Integration over the adelic
points of the radical of `C` inside the Levi subgroup of `C.adjacentMerge j h`, for the Haar
measure giving the rational quotient mass one, is integration over `X ∈ M_{b×a}(𝔸)` of the value
at `adjacentMergeLeviPoint C j h X` for `rectangleMeasure F b a`. -/
theorem integral_adjacentMergeLevi_eq_rectangle (f : AdelicGroupPoints F GLG → ℂ) :
    (∫ x : adelicPoints F GLG (leviUnipotent (Fin N) RF (blockShapeWeight C)
        (blockShapeWeight (C.adjacentMerge j h))),
      f x.val ∂normalizedHaarMeasure F GLG (leviUnipotent (Fin N) RF (blockShapeWeight C)
        (blockShapeWeight (C.adjacentMerge j h)))) =
      ∫ X, f (adjacentMergeLeviPoint C j h X)
        ∂RankinSelbergGlobal.rectangleMeasure F (C.size ⟨j, by omega⟩) (C.size ⟨j + 1, h⟩) := by
  rw [blockShapeWeight_eq_standardBlockWeight_insert C j h,
    ← standardBlockWeight_eq_blockShapeWeight (C.adjacentMerge j h)]
  let D := C.adjacentMerge j h
  let m := C.adjacentMergeIndex j h
  let c := adjacentMergeCut C j h
  let hd := adjacentMerge_size_eq C j h
  let α := singleCutLeviAdelicEquiv D F m c
  let Ψ : AdelicGroupPoints F (groupScheme (Fin (D.size m)) RF) → AdelicGroupPoints F GLG :=
    fun y => (GeneralLinearGroupPoints.adelicEquiv F N).symm
      (blockShapeSingleEmbedding D (Adeles F) m
        (GeneralLinearGroupPoints.adelicEquiv F (D.size m) y))
  have hα := measurePreserving_normalizedHaarMeasure_of_rational_iff F _ _ α
    (singleCutLeviAdelicEquiv_mem_rationalSubgroup_iff D F m c)
  have hΨ : ∀ u, (α u).val = Ψ u.val := fun u =>
    (MulEquiv.eq_symm_apply _).mpr (singleCutLeviAdelicEquiv_val D F m c u)
  have hU : blockUnipotent (Fin (D.size m)) RF (oneCutWeight c) =
      GeneralLinearBlockUnipotent.subgroup F hd :=
    congrArg (blockUnipotent (Fin (D.size m)) RF) (oneCutWeight_adjacentMergeCut C j h)
  have hcoord : ∀ X, GeneralLinearGroupPoints.adelicEquiv F (D.size m)
      ((GeneralLinearBlockUnipotent.adelicCoordinates F hd).symm (Multiplicative.ofAdd X)).val =
        Langlands.GeneralLinear.blockUnipotent hd X := fun X =>
    (GeneralLinearGroupPoints.adelicEquiv F (D.size m)).apply_symm_apply
      (Langlands.GeneralLinear.blockUnipotent hd X)
  calc
    _ = ∫ u, f (α u).val ∂normalizedHaarMeasure F (groupScheme (Fin (D.size m)) RF)
          (blockUnipotent (Fin (D.size m)) RF (oneCutWeight c)) :=
      (hα.integral_comp α.toHomeomorph.measurableEmbedding (fun x => f x.val)).symm
    _ = ∫ u, (f ∘ Ψ) u.val ∂normalizedHaarMeasure F (groupScheme (Fin (D.size m)) RF)
          (blockUnipotent (Fin (D.size m)) RF (oneCutWeight c)) := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun u => congrArg f (hΨ u))
    _ = ∫ X, (f ∘ Ψ) ((GeneralLinearBlockUnipotent.adelicCoordinates F hd).symm
          (Multiplicative.ofAdd X)).val ∂RankinSelbergGlobal.rectangleMeasure F _ _ :=
      integral_eq_rectangle_of_eq_twoBlock hd _ hU (f ∘ Ψ)
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
      change f ((GeneralLinearGroupPoints.adelicEquiv F N).symm
        (blockShapeSingleEmbedding D (Adeles F) m (GeneralLinearGroupPoints.adelicEquiv F (D.size m)
          ((GeneralLinearBlockUnipotent.adelicCoordinates F hd).symm
            (Multiplicative.ofAdd X)).val))) = f (adjacentMergeLeviPoint C j h X)
      rw [hcoord]
      rfl

end Merge

section Swap

open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints GeneralLinearBlockSemidirect

variable (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length)

private local instance :
    IsAffine (blockParabolicScheme (Fin N) RF (blockShapeWeight B)).X.left :=
  AdelicBlockEisensteinGeometry.blockParabolic_isAffine F B

private local instance :
    IsClosedImmersion (blockParabolicHom (Fin N) RF (blockShapeWeight B)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin N) RF (blockShapeWeight B)

/-- **The elementary intertwining integral of an adjacent block swap in matrix coordinates.** For
the standard parabolic of a block shape `B` and the transposition `s` of its blocks `j` and
`j + 1`, with `C = B.permute s`, the elementary intertwining integral at the permutation point of
`B.blockPermutation s` is the integral over `X ∈ M_{b×a}(𝔸)` of `φ_λ(w⁻¹ u(X) g)`, where `b` and `a`
are the sizes of the blocks `j` and `j + 1` of `C`, `u(X) = adjacentMergeLeviPoint C j h X`, and
the measure is `rectangleMeasure F b a`. -/
theorem intertwiningIntegral_adjacentSwap_eq_rectangle
    {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ blockParabolicScheme (Fin N) RF (blockShapeWeight B)) (jV : V ⟶ GLG)
    [IsAffine V.X.left] [IsClosedImmersion jV.hom.hom.left]
    (hU : SubgroupFunctor.range (iU ≫ blockParabolicHom (Fin N) RF (blockShapeWeight B)) =
      blockUnipotent (Fin N) RF (blockShapeWeight B))
    (hV : SubgroupFunctor.range jV =
      blockUnipotent (Fin N) RF (blockShapeWeight (B.permute (B.adjacentSwap j h))))
    (hUu : IsUnipotent U) {φ : AdelicGroupPoints F GLG → ℂ}
    (hφ : IsLeftInvariantUnder F GLG
      (parabolicUnipotentImage F (blockParabolicHom (Fin N) RF (blockShapeWeight B)) iU) φ)
    (hφc : Continuous φ)
    (lam : ComplexCharacterParameter F (blockParabolicScheme (Fin N) RF (blockShapeWeight B)))
    (g : AdelicGroupPoints F GLG) :
    (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV
        (permPoint RF (B.blockPermutation (B.adjacentSwap j h))) φ lam g =
      ∫ X, (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B).parameterTwist φ lam
          ((innerAdelicPoint F GLG (permPoint RF (B.blockPermutation (B.adjacentSwap j h))))⁻¹ *
            adjacentMergeLeviPoint (B.permute (B.adjacentSwap j h)) j h X * g)
        ∂RankinSelbergGlobal.rectangleMeasure F
          ((B.permute (B.adjacentSwap j h)).size ⟨j, Nat.lt_of_succ_lt h⟩)
          ((B.permute (B.adjacentSwap j h)).size ⟨j + 1, h⟩) := by
  rw [intertwiningIntegral_adjacentSwap_eq_integral_levi B j h iU jV hU hV hUu hφ hφc lam g]
  exact integral_adjacentMergeLevi_eq_rectangle (B.permute (B.adjacentSwap j h)) j h
    (fun y => (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B).parameterTwist
      φ lam ((innerAdelicPoint F GLG
        (permPoint RF (B.blockPermutation (B.adjacentSwap j h))))⁻¹ * y * g))

end Swap

end Integral

end Langlands.Global.GeneralLinearIntertwiningLevi
