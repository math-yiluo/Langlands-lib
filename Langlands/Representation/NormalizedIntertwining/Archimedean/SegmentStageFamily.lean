import Langlands.Representation.NormalizedIntertwining.Archimedean.StageGK
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights

/-!
# Families of induced maps for the reversal inside segments

For families of maps of `(𝔤, K)`-modules on the copies of the blocks of each segment, the
induced maps along the segment block shape form a family on the segment shape. See the paired
Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Geometric (BlockRefinement)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {m : ℕ}

/-! ### The segment refinement -/

variable (n k : Fin m → ℕ)

/-- The refinement of the segment block shape into the copies of the blocks. -/
abbrev segRef : BlockRefinement (segmentBlockShape n k) :=
  fun i => BlockShape.uniform (k i + 1) (n i + 1) (Nat.succ_pos (n i))

/-- The refinement reversed inside each segment. -/
abbrev segRef' : BlockRefinement (segmentBlockShape n k) :=
  fun i => permutedShape (segRef n k i) Fin.revPerm

/-- The blocks of the refinement: the copies of `π_i`. -/
abbrev segInner (π : ∀ i, Block F (n i + 1)) : ∀ i, Blocks F (segRef n k i) :=
  fun i _ => π i

/-- The blocks of the reversed refinement. -/
abbrev segInner' (π : ∀ i, Block F (n i + 1)) : ∀ i, Blocks F (segRef' n k i) :=
  fun i => permutedBlocks Fin.revPerm (segInner n k π i)

variable {n k}

/-- The flattening map `(i, a) ↦` position of the block `a` of segment `i`. -/
abbrev segPos : (Σ i, Fin (k i + 1)) ≃ Fin (∑ i, (k i + 1)) :=
  (segmentBlockShape n k).flattenBlockEquiv (segRef n k)

/-- The coarse parameter: `z_i(s) = s_{(i, 0)} - c_i`. -/
noncomputable def segZ (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) : Fin m → ℂ :=
  fun i => s (segPos (n := n) ⟨i, 0⟩) - c i

/-- The inner parameter of segment `i`: `a ↦ s_{(i, a)} - z_i(s)`. -/
noncomputable def segU (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) (i : Fin m) : Fin (k i + 1) → ℂ :=
  fun a => s (segPos (n := n) ⟨i, a⟩) - segZ (n := n) c s i

theorem differentiable_segZ (c : Fin m → ℂ) :
    Differentiable ℂ (segZ (n := n) (k := k) c) :=
  differentiable_pi.mpr fun _ => (differentiable_apply _).sub_const _

theorem differentiable_segU (c : Fin m → ℂ) (i : Fin m) :
    Differentiable ℂ fun s => segU (n := n) (k := k) c s i :=
  differentiable_pi.mpr fun _ =>
    (differentiable_apply _).sub ((differentiable_apply _).sub_const _)

/-- The reversed parameter `w s`. -/
abbrev segRevParam (s : Fin (∑ i, (k i + 1)) → ℂ) : Fin (∑ i, (k i + 1)) → ℂ :=
  fun q => s ((segmentReversal k)⁻¹ q)

theorem segRevParam_sub (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) (i : Fin m) :
    (fun a => segRevParam s ((segmentBlockShape n k).flattenBlockEquiv (segRef' n k) ⟨i, a⟩) -
      segZ (n := n) c s i) = permutedParameter Fin.revPerm (segU (n := n) c s i) := by
  funext a
  change s ((segmentReversal k).symm (segmentPosition k ⟨i, a⟩)) - _ =
    segU (n := n) c s i (Fin.revPerm.symm a)
  rw [segmentReversal_symm, segmentReversal_position, Fin.revPerm_symm]
  rfl

/-! ### The induced numerators -/

variable {π : ∀ i, Block F (n i + 1)}

/-- The maps of the segments at the inner parameters of `s`, as maps of functions. -/
noncomputable def segT (A : ∀ i (u : Fin (k i + 1) → ℂ), InducedMap (segInner n k π i) u
      (segInner' n k π i) (permutedParameter Fin.revPerm u))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) (i : Fin m) :
    (Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ) :=
  inducedMapExtend (A i (segU (n := n) c s i))

/-- The induced map lands in the induced space of the reversed refinement. -/
theorem segStage_mem (A : ∀ i (u : Fin (k i + 1) → ℂ), InducedMap (segInner n k π i) u
      (segInner' n k π i) (permutedParameter Fin.revPerm u))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) {f : Langlands.GeneralLinear _ F → ℂ}
    (hf : f ∈ inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s) :
    stageMap (segmentBlockShape n k) (segZ (n := n) c s) (StageTensor.tensorMap (segT A c s)) f ∈
      inducedKFinite (flattenBlocks (segRef' n k) (segInner' n k π)) (segRevParam s) := by
  have hT : ∀ i, ∀ v ∈ inducedKFinite (segInner n k π i) (segU (n := n) c s i),
      segT A c s i v ∈ inducedSpace (segInner' n k π i) (fun a =>
        segRevParam s ((segmentBlockShape n k).flattenBlockEquiv (segRef' n k) ⟨i, a⟩) -
          segZ (n := n) c s i) := by
    intro i v hv
    have h1 := (inducedMapExtend_mem (A i (segU (n := n) c s i)) hv).1
    rw [segRevParam_sub]
    exact h1
  have hTK : ∀ i, ∀ v ∈ inducedKFinite (segInner n k π i) (segU (n := n) c s i),
      ∀ g ∈ unitaryCompact F ((segmentBlockShape n k).size i),
        segT A c s i (Whittaker.rightTranslation ℂ _ g v) =
          Whittaker.rightTranslation ℂ _ g (segT A c s i v) :=
    fun i v hv g hg => inducedMapExtend_rightTranslation _ hv hg
  have hTR : ∀ i, ∀ v ∈ inducedKFinite (segInner n k π i) (segU (n := n) c s i), ∀ X,
      segT A c s i (rightDerivative (matrixModel F ((segmentBlockShape n k).size i)) X v) =
        rightDerivative (matrixModel F ((segmentBlockShape n k).size i)) X (segT A c s i v) :=
    fun i v hv X => inducedMapExtend_rightDerivative _ hv X
  exact stageMap_flatten_mem_inducedKFinite (D := segRef n k) (π := segInner n k π)
    (D' := segRef' n k) (ρ := segInner' n k π) (s := s) (s' := segRevParam s)
    (segZ (n := n) c s) hT hTK hTR hf

/-- The induced numerator, a map of `(𝔤, K)`-modules. -/
noncomputable def segNum (A : ∀ i (u : Fin (k i + 1) → ℂ), InducedMap (segInner n k π i) u
      (segInner' n k π i) (permutedParameter Fin.revPerm u))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) :
    InducedMap (flattenBlocks (segRef n k) (segInner n k π)) s
      (flattenBlocks (segRef' n k) (segInner' n k π)) (segRevParam s) :=
  ⟨(stageMap (segmentBlockShape n k) (segZ (n := n) c s)
      (StageTensor.tensorMap (segT A c s))).restrict fun _ hf => segStage_mem A c s hf,
    stageMap_mem_coefficientIntertwiners
      (Z := fun i => inducedKFinite (segInner n k π i) (segU (n := n) c s i))
      (V₁ := inducedSpace (flattenBlocks (segRef n k) (segInner n k π)) s)
      (V₂ := inducedSpace (flattenBlocks (segRef' n k) (segInner' n k π)) (segRevParam s))
      (fun _ _ hv => hv.1.1) (fun _ _ hv => (inducedMapExtend_mem _ hv).1.1)
      (fun _ _ hv _ hg => inducedMapExtend_rightTranslation _ hv hg)
      (fun _ _ hv X => inducedMapExtend_rightDerivative _ hv X)
      (fun _ hv => hv.1) (fun g _ _ hv => rightTranslation_mem_inducedSpace hv g)
      (fun X _ hv => rightDerivative_mem_inducedSpace hv X)
      (fun _ hv u hu g => (hv.2 []).1 u (unipotentSubgroup_le_flatten _ hu) g)
      (fun _ hv _ hκ => slice_mem_prodSpan_of_flatten _ hv hκ)
      (fun _ hv => hv.1) (fun g _ _ hv => rightTranslation_mem_inducedSpace hv g)
      (fun X _ hv => rightDerivative_mem_inducedSpace hv X) _⟩

theorem segNum_apply (A : ∀ i (u : Fin (k i + 1) → ℂ), InducedMap (segInner n k π i) u
      (segInner' n k π i) (permutedParameter Fin.revPerm u))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s) :
    ((segNum A c s).1 f : Langlands.GeneralLinear _ F → ℂ) =
      stageMap (segmentBlockShape n k) (segZ (n := n) c s)
        (StageTensor.tensorMap (segT A c s)) f :=
  rfl

/-! ### The compact chart -/

/-- The compact chart as functions on pairs. -/
def chartUncurry {M : ℕ} (B : BlockShape M) :
    CompactChart F B →ₗ[ℂ] (unitaryCompact F M × B.Levi F → ℂ) where
  toFun φ p := φ p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Functions on pairs as the compact chart. -/
def chartCurry {M : ℕ} (B : BlockShape M) :
    (unitaryCompact F M × B.Levi F → ℂ) →ₗ[ℂ] CompactChart F B where
  toFun g κ y := g (κ, y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The chart numerator of the segment `i`, acting on functions of the pairs
`(k, y) ∈ K_i × M_{D_i}`. -/
noncomputable def segTc (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) (i : Fin m) :
    (unitaryCompact F ((segmentBlockShape n k).size i) × (segRef n k i).Levi F → ℂ) →ₗ[ℂ]
      (unitaryCompact F ((segmentBlockShape n k).size i) × (segRef n k i).Levi F → ℂ) :=
  chartUncurry (segRef' n k i) ∘ₗ (P i).chartNumerator (segU (n := n) c s i) ∘ₗ
    chartCurry (segRef n k i)

theorem segTc_apply (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) (i : Fin m)
    (g : unitaryCompact F ((segmentBlockShape n k).size i) × (segRef n k i).Levi F → ℂ) (p) :
    segTc P c s i g p = (P i).chartNumerator (segU (n := n) c s i) (chartCurry _ g) p.1 p.2 :=
  rfl

variable (n k) in
/-- A compact chart of the segment shape read on the pairs `(k_i, y_i)` of the segments. -/
noncomputable def segChartFun (φ : CompactChart F ((segmentBlockShape n k).flatten (segRef n k)))
    (κ : unitaryCompact F (∑ i, (k i + 1) * (n i + 1))) :
    (∀ i, unitaryCompact F ((segmentBlockShape n k).size i) × (segRef n k i).Levi F) → ℂ :=
  fun p => φ ⟨(segmentBlockShape n k).leviEmbedding F (fun i => ((p i).1 :
      Langlands.GeneralLinear ((segmentBlockShape n k).size i) F)) * κ,
    mul_mem (leviEmbedding_mem_unitaryCompact' fun i => (p i).1.2) κ.2⟩
    ((Geometric.flattenedLeviProductEquiv F (segmentBlockShape n k) (segRef n k)).symm
      fun i => (p i).2)

variable (n k) in
/-- A function on the segment block Levi read on the pairs `(k_i, y_i)`: the product of the
slices of its factors at `k_i`, evaluated at `y_i`. -/
noncomputable def segChartTilde (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (Ψ : (segmentBlockShape n k).Levi F → ℂ) :
    (∀ i, unitaryCompact F ((segmentBlockShape n k).size i) × (segRef n k i).Levi F) → ℂ :=
  fun p => (∏ i, inducingCharacter (segRef n k i) (segU (n := n) c s i) (p i).2)⁻¹ *
    Ψ fun i => (segRef n k i).leviEmbedding F (p i).2 *
      ((p i).1 : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F)

theorem segChartTilde_add (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (Ψ₁ Ψ₂ : (segmentBlockShape n k).Levi F → ℂ) :
    segChartTilde n k c s (Ψ₁ + Ψ₂) = segChartTilde n k c s Ψ₁ + segChartTilde n k c s Ψ₂ := by
  funext p
  simp only [segChartTilde, Pi.add_apply, mul_add]

theorem segChartTilde_smul (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) (a : ℂ)
    (Ψ : (segmentBlockShape n k).Levi F → ℂ) :
    segChartTilde n k c s (a • Ψ) = a • segChartTilde n k c s Ψ := by
  funext p
  simp only [segChartTilde, Pi.smul_apply, smul_eq_mul]
  ring

theorem segChartTilde_zero (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) :
    segChartTilde (F := F) n k c s 0 = 0 := by
  funext p
  simp only [segChartTilde, Pi.zero_apply, mul_zero]

/-- On a product of induced functions, the read function is the product of their compact
restrictions. -/
theorem segChartTilde_prod (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    {v : ∀ i, Langlands.GeneralLinear ((segmentBlockShape n k).size i) F → ℂ}
    (hv : ∀ i, v i ∈ inducedKFinite (segInner n k π i) (segU (n := n) c s i)) :
    segChartTilde n k c s (fun x => ∏ i, v i (x i)) =
      fun p => ∏ i, chartUncurry (segRef n k i) (compactRestriction ⟨v i, hv i⟩) (p i) := by
  funext p
  simp only [segChartTilde, chartUncurry, compactRestriction, LinearMap.coe_mk, AddHom.coe_mk,
    slice]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

open StageTensor in
/-- **The chart identity.** For `Ψ` in the span of products of the block inductions, the
flattened slice at `1` of the induced map applied to `Ψ` is computed by the chart numerators of
the segments. -/
theorem segChart_identity
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) {Ψ : (segmentBlockShape n k).Levi F → ℂ}
    (hΨ : Ψ ∈ RealLeviProducts.prodSpan fun i =>
      inducedKFinite (segInner n k π i) (segU (n := n) c s i))
    (x : ((segmentBlockShape n k).flatten (segRef' n k)).Levi F) :
    (∏ i, inducingCharacter (segRef' n k i) (permutedParameter Fin.revPerm (segU (n := n) c s i))
        (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i))⁻¹ *
      tensorMap (segT (fun i => (P i).num) c s) Ψ (coarseLevi (segRef' n k) x) =
    tensorMap (segTc P c s) (segChartTilde n k c s Ψ)
      (fun i => ((1 : unitaryCompact F ((segmentBlockShape n k).size i)),
        (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i : (segRef n k i).Levi F))) := by
  induction hΨ using prodSpan_induction with
  | hprod v hv =>
    have h2 := tensorMap_prod (segTc P c s)
      (fun i => chartUncurry (segRef n k i) (compactRestriction ⟨v i, hv i⟩))
    rw [segChartTilde_prod c s hv, tensorMap_prod]
    erw [h2]
    simp only [coarseLevi_apply]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [segTc_apply]
    have hc := congrFun (congrFun ((P i).chart (segU (n := n) c s i) ⟨v i, hv i⟩) 1)
      (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i)
    refine Eq.trans ?_ hc
    have hT : segT (fun i => (P i).num) c s i (v i) =
        (((P i).num (segU (n := n) c s i)).1 ⟨v i, hv i⟩ : Langlands.GeneralLinear _ F → ℂ) :=
      inducedMapExtend_apply _ (hv i)
    rw [hT]
    simp only [compactRestriction, LinearMap.coe_mk, AddHom.coe_mk, slice, mul_one,
      OneMemClass.coe_one]
  | hzero =>
    rw [segChartTilde_zero, map_zero, map_zero]
    simp
  | hadd φ ψ _ _ h₁ h₂ =>
    rw [segChartTilde_add, map_add, map_add, Pi.add_apply, Pi.add_apply, mul_add, h₁, h₂]
  | hsmul a φ _ h₁ =>
    rw [segChartTilde_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm, h₁]

/-- The compact restriction of an induced function, read on the pairs of the segments, is the
read function of its slice along the segment block shape. -/
theorem segChartFun_compactRestriction (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s)
    (κ : unitaryCompact F (∑ i, (k i + 1) * (n i + 1))) :
    segChartFun n k (compactRestriction f) κ =
      segChartTilde n k c s (slice (segmentBlockShape n k) (segZ (n := n) c s) f κ) := by
  funext p
  let k' : (segmentBlockShape n k).Levi F := fun i =>
    ((p i).1 : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F)
  have hk' : ∀ i, k' i ∈ unitaryCompact F ((segmentBlockShape n k).size i) := fun i => (p i).1.2
  let y := (Geometric.flattenedLeviProductEquiv F _ (segRef n k)).symm fun i => (p i).2
  have h1 := slice_coarseLevi (D := segRef n k) s (segZ (n := n) c s)
    (f : Langlands.GeneralLinear _ F → ℂ)
    ((segmentBlockShape n k).leviEmbedding F k' * κ.1) y
  rw [slice_leviEmbedding_mul _ _ _ k' hk' κ, MulEquiv.apply_symm_apply] at h1
  have hc : coarseLevi (segRef n k) y * k' = fun i =>
      (segRef n k i).leviEmbedding F (p i).2 *
        ((p i).1 : Langlands.GeneralLinear ((segmentBlockShape n k).size i) F) := by
    funext i
    rw [Pi.mul_apply, coarseLevi_symm]
  dsimp only at h1
  rw [hc] at h1
  have hne : (∏ i, inducingCharacter (segRef n k i) (segU (n := n) c s i) (p i).2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => inducingCharacter_ne_zero _ _
  change slice _ s (f : Langlands.GeneralLinear _ F → ℂ)
    ((segmentBlockShape n k).leviEmbedding F k' * κ.1) y = _
  rw [segChartTilde]
  refine (eq_inv_mul_iff_mul_eq₀ hne).mpr ?_
  exact h1.symm

open StageTensor in
/-- The chart map of the induced family at `s`. -/
noncomputable def segChartMap
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ) :
    CompactChart F ((segmentBlockShape n k).flatten (segRef n k)) →ₗ[ℂ]
      CompactChart F ((segmentBlockShape n k).flatten (segRef' n k)) where
  toFun φ κ x := tensorMap (segTc P c s) (segChartFun n k φ κ)
    (fun i => ((1 : unitaryCompact F ((segmentBlockShape n k).size i)),
      (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i : (segRef n k i).Levi F)))
  map_add' φ ψ := by
    funext κ x
    change tensorMap (segTc P c s) (segChartFun n k φ κ + segChartFun n k ψ κ) _ = _
    rw [map_add]
    rfl
  map_smul' a φ := by
    funext κ x
    change tensorMap (segTc P c s) (a • segChartFun n k φ κ) _ = _
    rw [map_smul]
    rfl

open StageTensor in
/-- **The chart of the induced family.** -/
theorem segChartMap_compactRestriction
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s) :
    compactRestriction ((segNum (fun i => (P i).num) c s).1 f) =
      segChartMap P c s (compactRestriction f) := by
  funext κ x
  have hZ := slice_mem_prodSpan_of_flatten (segZ (n := n) c s) f.2 κ.2
  have heq : IsSliceEquivariant (segmentBlockShape n k) (segZ (n := n) c s)
      (tensorMap (segT (fun i => (P i).num) c s)) f :=
    isSliceEquivariant_tensorMap (fun i _ hv _ hg => inducedMapExtend_rightTranslation _ hv hg)
      fun κ hκ => slice_mem_prodSpan_of_flatten _ f.2 hκ
  have h1 := slice_flatten_stageMap (D := segRef' n k) heq (segRevParam s) 1 κ.2 x
  simp only [OneMemClass.coe_one, one_mul, map_one, inducingCharacter_one, mul_one,
    one_mul] at h1
  refine h1.trans ?_
  have h2 := segChart_identity P c s hZ x
  have h3 := segChartFun_compactRestriction c s f κ
  have hχ : (∏ i, inducingCharacter (segRef' n k i)
      (fun j => segRevParam s ((segmentBlockShape n k).flattenBlockEquiv (segRef' n k) ⟨i, j⟩) -
        segZ (n := n) c s i)
      (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i)) =
      ∏ i, inducingCharacter (segRef' n k i)
        (permutedParameter Fin.revPerm (segU (n := n) c s i))
        (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i) :=
    Finset.prod_congr rfl fun i _ =>
      congrArg (fun u => inducingCharacter (segRef' n k i) u
        (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i)) (segRevParam_sub c s i)
  calc _ = (∏ i, inducingCharacter (segRef' n k i)
        (permutedParameter Fin.revPerm (segU (n := n) c s i))
        (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i))⁻¹ *
        tensorMap (segT (fun i => (P i).num) c s)
          (slice (segmentBlockShape n k) (segZ (n := n) c s) f κ.1)
          (coarseLevi (segRef' n k) x) := congrArg (fun a => a⁻¹ * _) hχ
    _ = _ := h2
    _ = _ := by
      change _ = tensorMap (segTc P c s) (segChartFun n k (compactRestriction f) κ) _
      rw [h3]

/-! ### Holomorphy of the chart -/

theorem differentiable_finset_prod' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (u : Finset ι) {f : ι → E → ℂ} (h : ∀ i ∈ u, Differentiable ℂ (f i)) :
    Differentiable ℂ fun x => ∏ i ∈ u, f i x := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const 1
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

open StageTensor in
/-- On a fixed element of a span of products, the tensor product of the chart numerators is
entire in the parameter. -/
theorem differentiable_tensorMap_segTc
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ)
    {W : ∀ i, Submodule ℂ
      (unitaryCompact F ((segmentBlockShape n k).size i) × (segRef n k i).Levi F → ℂ)}
    {Φ : (∀ i, unitaryCompact F ((segmentBlockShape n k).size i) × (segRef n k i).Levi F) → ℂ}
    (hΦ : Φ ∈ RealLeviProducts.prodSpan W)
    (p : ∀ i, unitaryCompact F ((segmentBlockShape n k).size i) × (segRef n k i).Levi F) :
    Differentiable ℂ fun s => tensorMap (segTc P c s) Φ p := by
  induction hΦ using prodSpan_induction with
  | hprod v hv =>
    have e : (fun s => tensorMap (segTc P c s) (fun κ => ∏ j, v j (κ j)) p) =
        fun s => ∏ i, segTc P c s i (v i) (p i) :=
      funext fun s => congrFun (tensorMap_prod (segTc P c s) v) p
    refine (congrArg (Differentiable ℂ) e).mpr ?_
    refine differentiable_finset_prod' (f := fun i s => segTc P c s i (v i) (p i)) _
      fun i _ => ?_
    exact ((P i).chartNumerator_differentiable (chartCurry (segRef n k i) (v i)) (p i).1
        (p i).2).comp (differentiable_segU (n := n) c i)
  | hzero =>
    simp only [map_zero, Pi.zero_apply]
    exact differentiable_const 0
  | hadd φ ψ _ _ h₁ h₂ =>
    have e : (fun s => tensorMap (segTc P c s) (φ + ψ) p) =
        fun s => tensorMap (segTc P c s) φ p + tensorMap (segTc P c s) ψ p := by
      funext s
      rw [map_add]
      rfl
    rw [e]
    exact h₁.add h₂
  | hsmul a φ _ h₁ =>
    have e : (fun s => tensorMap (segTc P c s) (a • φ) p) =
        fun s => a * tensorMap (segTc P c s) φ p := by
      funext s
      rw [map_smul]
      rfl
    rw [e]
    exact h₁.const_mul a

/-- The read function of a slice of an induced function lies in a span of products. -/
theorem segChartTilde_mem (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    {Ψ : (segmentBlockShape n k).Levi F → ℂ}
    (hΨ : Ψ ∈ RealLeviProducts.prodSpan fun i =>
      inducedKFinite (segInner n k π i) (segU (n := n) c s i)) :
    segChartTilde n k c s Ψ ∈ RealLeviProducts.prodSpan fun i =>
      (⊤ : Submodule ℂ
        (unitaryCompact F ((segmentBlockShape n k).size i) × (segRef n k i).Levi F → ℂ)) := by
  induction hΨ using StageTensor.prodSpan_induction with
  | hprod v hv =>
    rw [segChartTilde_prod c s hv]
    exact StageTensor.prod_mem_prodSpan fun _ => Submodule.mem_top
  | hzero => rw [segChartTilde_zero]; exact Submodule.zero_mem _
  | hadd φ ψ _ _ h₁ h₂ => rw [segChartTilde_add]; exact Submodule.add_mem _ h₁ h₂
  | hsmul a φ _ h₁ => rw [segChartTilde_smul]; exact Submodule.smul_mem _ a h₁

/-! ### The induced family -/

variable (n k π) in
/-- A linear left inverse of the compact restriction at the parameter `0`. -/
noncomputable def segProj :
    CompactChart F ((segmentBlockShape n k).flatten (segRef n k)) →ₗ[ℂ]
      inducedKFinite (flattenBlocks (segRef n k) (segInner n k π))
        (0 : Fin (∑ i, (k i + 1)) → ℂ) :=
  Classical.choose (LinearMap.exists_leftInverse_of_injective
    (compactRestriction (π := flattenBlocks (segRef n k) (segInner n k π))
      (s := (0 : Fin (∑ i, (k i + 1)) → ℂ)))
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective _)))

theorem segProj_compactRestriction
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π))
      (0 : Fin (∑ i, (k i + 1)) → ℂ)) :
    segProj n k π (compactRestriction f) = f :=
  LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_leftInverse_of_injective
    (compactRestriction (π := flattenBlocks (segRef n k) (segInner n k π))
      (s := (0 : Fin (∑ i, (k i + 1)) → ℂ)))
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective _)))) f

theorem compactRestriction_segProj (s : Fin (∑ i, (k i + 1)) → ℂ)
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s) :
    compactRestriction (segProj n k π (compactRestriction f)) = compactRestriction f := by
  have h := compactRestriction_changeExponents ((segmentBlockShape n k).flatten (segRef n k))
    (flattenBlocks (segRef n k) (segInner n k π)) s (0 : Fin (∑ i, (k i + 1)) → ℂ) f
  rw [← h, segProj_compactRestriction]

/-- The chart map applied to a compact restriction is entire in the parameter. -/
theorem segChart_differentiable
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ)
    (f₀ : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π))
      (0 : Fin (∑ i, (k i + 1)) → ℂ))
    (κ : unitaryCompact F (∑ i, (k i + 1) * (n i + 1)))
    (x : ((segmentBlockShape n k).flatten (segRef' n k)).Levi F) :
    Differentiable ℂ fun s => segChartMap P c s (compactRestriction f₀) κ x := by
  have hZ := slice_mem_prodSpan_of_flatten (D := segRef n k) (π := segInner n k π)
    (segZ (n := n) (k := k) c (0 : Fin (∑ i, (k i + 1)) → ℂ)) f₀.2 κ.2
  have hmem := segChartTilde_mem (π := π) c (0 : Fin (∑ i, (k i + 1)) → ℂ) hZ
  have h := differentiable_tensorMap_segTc P c hmem
    (fun i => ((1 : unitaryCompact F ((segmentBlockShape n k).size i)),
      (Geometric.flattenedLeviProductEquiv F _ (segRef' n k) x i : (segRef n k i).Levi F)))
  have hf₀ := segChartFun_compactRestriction (π := π) c (0 : Fin (∑ i, (k i + 1)) → ℂ) f₀ κ
  refine (congrArg (Differentiable ℂ) (funext fun s => ?_)).mpr h
  change StageTensor.tensorMap (segTc P c s) (segChartFun n k (compactRestriction f₀) κ) _ = _
  rw [hf₀]
  rfl

theorem segFamily_chart
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s) :
    compactRestriction ((segNum (fun i => (P i).num) c s).1 f) =
      segChartMap P c s (compactRestriction (segProj n k π (compactRestriction f))) := by
  refine (segChartMap_compactRestriction P c s f).trans ?_
  rw [compactRestriction_segProj]

/-- **The induced family.** For families `P_i` of maps of `(𝔤, K)`-modules on the copies of the
blocks of the segments, the induced maps with coarse parameter `z_i(s) = s_{(i, 0)} - c_i` form a
family on the segment shape with denominator `∏_i den_i(s|_i - z_i(s))`. -/
noncomputable def segFamily
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (hne : ∃ s, ∀ i, (P i).den (segU (n := n) c s i) ≠ 0) :
    MeromorphicFamily (flattenBlocks (segRef n k) (segInner n k π))
      (flattenBlocks (segRef' n k) (segInner' n k π)) id segRevParam where
  den s := ∏ i, (P i).den (segU (n := n) c s i)
  den_differentiable := differentiable_finset_prod' _ fun i _ =>
    (P i).den_differentiable.comp (differentiable_segU (n := n) c i)
  den_ne_zero := by
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, Finset.prod_ne_zero_iff.mpr fun i _ => hs i⟩
  chartNumerator s := segChartMap P c s ∘ₗ
    (compactRestriction (π := flattenBlocks (segRef n k) (segInner n k π))
      (s := (0 : Fin (∑ i, (k i + 1)) → ℂ))) ∘ₗ segProj n k π
  chartNumerator_differentiable φ κ x :=
    segChart_differentiable P c (segProj n k π φ) κ x
  num s := segNum (fun i => (P i).num) c s
  chart s f := segFamily_chart P c s f

theorem segFamily_den
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (hne : ∃ s, ∀ i, (P i).den (segU (n := n) c s i) ≠ 0)
    (s : Fin (∑ i, (k i + 1)) → ℂ) :
    (segFamily P c hne).den s = ∏ i, (P i).den (segU (n := n) c s i) :=
  rfl

theorem segFamily_num_apply
    (P : ∀ i, MeromorphicFamily (segInner n k π i) (segInner' n k π i) id
      (permutedParameter Fin.revPerm))
    (c : Fin m → ℂ) (hne : ∃ s, ∀ i, (P i).den (segU (n := n) c s i) ≠ 0)
    (s : Fin (∑ i, (k i + 1)) → ℂ)
    (f : inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s) :
    (((segFamily P c hne).num s).1 f : Langlands.GeneralLinear _ F → ℂ) =
      stageMap (segmentBlockShape n k) (segZ (n := n) c s)
        (StageTensor.tensorMap (segT (fun i => (P i).num) c s)) f :=
  rfl

end Langlands.NormalizedIntertwining.Archimedean.Stages
