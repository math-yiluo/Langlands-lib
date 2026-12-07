import Langlands.Representation.NormalizedIntertwining.CocycleGammaTelescope
import Langlands.Representation.NormalizedIntertwining.RefinementPresentationPullback
import Langlands.Representation.NormalizedIntertwining.RefinementTargetEquiv

/-! # Opposite compositions through block refinement -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Combinatorics

/-- Shape transport of a permutation casts its input and output labels. -/
theorem shapeCastPermutation_apply {n : ℕ} {S Q : BlockShape n} (h : S = Q)
    (σ : Equiv.Perm (Fin S.length)) (a : Fin Q.length) :
    (h ▸ σ : Equiv.Perm (Fin Q.length)) a =
      Fin.cast (congrArg BlockShape.length h)
        (σ (Fin.cast (congrArg BlockShape.length h.symm) a)) := by
  cases h
  rfl

/-- Shape transport of a parameter function casts its input labels. -/
theorem shapeCastParameter_apply {n : ℕ} {S Q : BlockShape n} (h : S = Q)
    (z : Fin S.length → ℂ) (a : Fin Q.length) :
    (h ▸ z : Fin Q.length → ℂ) a = z (Fin.cast (congrArg BlockShape.length h.symm) a) := by
  cases h
  rfl

/-- The numbering of a flattened list depends only on the lengths of the inner
lists, so reindexing the outer blocks by a map equal to the identity does not
change the position of an inner block. -/
theorem finSigmaFinEquiv_val_comp {L : ℕ} (n : Fin L → ℕ) (g : Fin L → Fin L)
    (hg : ∀ k, g k = k) (i : Fin L) (a : Fin (n (g i))) :
    ((finSigmaFinEquiv (n := fun k => n (g k)) ⟨i, a⟩ : Fin (∑ k, n (g k))) : ℕ) =
      ((finSigmaFinEquiv (n := n) ⟨g i, a⟩ : Fin (∑ k, n k)) : ℕ) := by
  obtain rfl : g = id := funext hg
  rfl

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))

local notation "Bσ" => permutedShape B σ
local notation "Sσ" => permutedRefinement B S σ
local notation "D" => B.flatten S
local notation "τ" => refinedPermutation B S σ

/-- The flattened permuted shape has as many blocks as the flattened shape. -/
theorem refinedFlatten_length : ((Bσ).flatten Sσ).length = (B.flatten S).length :=
  (congrArg BlockShape.length (permutedShape_flatten B S σ)).trans rfl

/-- An inner block of the permuted coarse shape sits, after the inverse refined
permutation, at the same inner position of the original coarse block. -/
theorem refinedFlatten_index_match (k : Fin ((Bσ).flatten Sσ).length) :
    (B.flattenBlockEquiv S).symm ((τ).symm (Fin.cast (refinedFlatten_length B S σ) k)) =
      ⟨σ⁻¹ (((Bσ).flattenBlockEquiv Sσ).symm k).1, (((Bσ).flattenBlockEquiv Sσ).symm k).2⟩ := by
  obtain ⟨q, rfl⟩ := ((Bσ).flattenBlockEquiv Sσ).surjective k
  have hq : Fin.cast (refinedFlatten_length B S σ) ((Bσ).flattenBlockEquiv Sσ q) =
      permutedFlattenBlockEquiv B S σ q :=
    Fin.ext (permutedFlattenBlockEquiv_val B S σ q).symm
  rw [hq, Equiv.symm_apply_apply]
  change (B.flattenBlockEquiv S).symm ((τ).symm (τ (B.flattenBlockEquiv S ⟨σ⁻¹ q.1, q.2⟩))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Refining the permuted shape by the permuted refinement and then applying the
refined permutation of an inverse of `σ` returns every inner block to its place. -/
theorem refinedFlatten_permutation_mul (ρ : Equiv.Perm (Fin B.length)) (h : ρ * σ = 1) :
    ∀ x, (permutedShape_flatten B S σ ▸ refinedPermutation (Bσ) (Sσ) ρ :
      Equiv.Perm (Fin (permutedShape D τ).length)) (τ x) = x := by
  have hρσ : ∀ k, σ⁻¹ (ρ⁻¹ k) = k := fun k => by
    rw [← Equiv.Perm.mul_apply, ← mul_inv_rev, h, inv_one, Equiv.Perm.one_apply]
  intro x
  obtain ⟨q, rfl⟩ := ((Equiv.sigmaCongrLeft (β := fun j => Fin (S j).length)
    (ρ⁻¹.trans σ⁻¹)).trans (B.flattenBlockEquiv S)).surjective x
  obtain ⟨i, a⟩ := q
  change (permutedShape_flatten B S σ ▸ refinedPermutation (Bσ) (Sσ) ρ :
      Equiv.Perm (Fin (permutedShape D τ).length))
      (τ (B.flattenBlockEquiv S ⟨σ⁻¹ (ρ⁻¹ i), a⟩)) = B.flattenBlockEquiv S ⟨σ⁻¹ (ρ⁻¹ i), a⟩
  rw [shapeCastPermutation_apply]
  have h₁ : Fin.cast (congrArg BlockShape.length (permutedShape_flatten B S σ).symm)
      (τ (B.flattenBlockEquiv S ⟨σ⁻¹ (ρ⁻¹ i), a⟩)) =
      (Bσ).flattenBlockEquiv Sσ ⟨ρ⁻¹ i, a⟩ :=
    Fin.ext (refinedPermutation_apply_val B S σ (ρ⁻¹ i) a)
  rw [h₁]
  apply Fin.ext
  refine (refinedPermutation_apply_val (Bσ) (Sσ) ρ i a).trans ?_
  exact finSigmaFinEquiv_val_comp (fun k => (S k).length) (fun k => σ⁻¹ (ρ⁻¹ k)) hρσ i a

end Combinatorics

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {N : ℕ}
  (B : BlockShape N) (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))

local notation "Bσ" => permutedShape B σ
local notation "Sσ" => permutedRefinement B S σ
local notation "D" => B.flatten S
local notation "τ" => refinedPermutation B S σ

section Transport

/-- A shape cast of a family of blocks is determined by its blocks. -/
theorem castBlocks_eq_of_heq {D₁ D₂ : BlockShape N} (h : D₁ = D₂)
    {δ₁ : Blocks.{uF, uV} T D₁} {δ₂ : Blocks.{uF, uV} T D₂}
    (hδ : ∀ k, HEq (δ₁ k) (δ₂ (Fin.cast (congrArg BlockShape.length h) k))) :
    (h ▸ δ₁ : Blocks.{uF, uV} T D₂) = δ₂ := by
  cases h
  exact funext fun k => eq_of_heq (hδ k)

/-- Coefficient transport along an equality of shapes and inducing blocks. -/
def blockTensorShapeCast {D₁ D₂ : BlockShape N} (h : D₁ = D₂) {δ₁ : Blocks.{uF, uV} T D₁}
    {δ₂ : Blocks.{uF, uV} T D₂} (hδ : (h ▸ δ₁ : Blocks.{uF, uV} T D₂) = δ₂) :
    BlockTensor T D₁ δ₁ ≃ₗ[ℂ] BlockTensor T D₂ δ₂ := by
  subst h
  subst hδ
  exact LinearEquiv.refl ℂ _

/-- Coefficient transport acts factorwise on a pure tensor. -/
theorem blockTensorShapeCast_tprod {D₁ D₂ : BlockShape N} (h : D₁ = D₂)
    {δ₁ : Blocks.{uF, uV} T D₁} {δ₂ : Blocks.{uF, uV} T D₂}
    (hδ : (h ▸ δ₁ : Blocks.{uF, uV} T D₂) = δ₂) (x : ∀ k, δ₁ k) (y : ∀ k, δ₂ k)
    (hxy : ∀ k, HEq (y k) (x (Fin.cast (congrArg BlockShape.length h.symm) k))) :
    blockTensorShapeCast T h hδ (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ y := by
  subst h
  subst hδ
  have hv : y = x := funext fun k => eq_of_heq (hxy k)
  subst hv
  rfl

/-- Transport an unnormalized presentation along an equality of shapes, inducing
blocks and permutation. On compact restrictions the source coefficients use the
transport of block tensors, and the target coefficients use that transport
conjugated by the two tensor reindexings. -/
theorem exists_unnormalizedPresentation_shapeCast [MeasurableSpace F.Carrier]
    {D₁ D₂ : BlockShape N} (h : D₁ = D₂) {δ₁ : Blocks.{uF, uV} T D₁}
    {δ₂ : Blocks.{uF, uV} T D₂} (hδ : (h ▸ δ₁ : Blocks.{uF, uV} T D₂) = δ₂)
    {σ₁ : Equiv.Perm (Fin D₁.length)} {σ₂ : Equiv.Perm (Fin D₂.length)}
    (hσ : (h ▸ σ₁ : Equiv.Perm (Fin D₂.length)) = σ₂) (μ : MeasureTheory.Measure F.Carrier)
    (P : RationalFamily δ₂ (permutedBlocks σ₂ δ₂) id (permutedParameter σ₂))
    (hP : IsUnnormalizedPresentation μ σ₂ δ₂ P) :
    ∃ P' : RationalFamily δ₁ (permutedBlocks σ₁ δ₁) id (permutedParameter σ₁),
      IsUnnormalizedPresentation μ σ₁ δ₁ P' ∧
      ∀ (z : Fin D₁.length → ℂ) (w : Fin D₂.length → ℂ), (h ▸ z : Fin D₂.length → ℂ) = w →
        (P'.IsRegularAt z ↔ P.IsRegularAt w) ∧
        ∀ (f : induced T D₁ δ₁ z) (f' : induced T D₂ δ₂ w),
          (∀ k, blockTensorShapeCast T h hδ (compactRestriction f k) =
            compactRestriction f' k) →
          ∀ k, tensorReindex δ₂ σ₂ (blockTensorShapeCast T h hδ
            ((tensorReindex δ₁ σ₁).symm (compactRestriction (P'.value z f) k))) =
            compactRestriction (P.value w f') k := by
  subst h
  subst hδ
  subst hσ
  refine ⟨P, hP, fun z w hzw => ?_⟩
  subst hzw
  refine ⟨Iff.rfl, fun f f' hff k => ?_⟩
  have hf : f = f' := by
    apply compactRestriction_injective
    exact funext fun k => hff k
  subst hf
  exact (tensorReindex δ₁ σ₁).apply_symm_apply _

variable (δ : ∀ i, Blocks.{uF, uV} T (S i)) (v : ∀ i, Fin (S i).length → ℝ)

local notation "δσ" => (fun i => δ (σ⁻¹ i))
local notation "vσ" => (fun i => v (σ⁻¹ i))
local notation "δD" => Parabolic.flattenedSmoothFamily F T B S δ

/-- Flattening the permuted blocks gives, after the shape cast, the permuted
flattened blocks. -/
theorem refinedFlatten_family_eq :
    (permutedShape_flatten B S σ ▸ Parabolic.flattenedSmoothFamily F T Bσ Sσ δσ :
      Blocks.{uF, uV} T (permutedShape D τ)) = permutedBlocks τ δD := by
  apply castBlocks_eq_of_heq T (permutedShape_flatten B S σ)
  intro k
  let C (r : (i : Fin B.length) × Fin (S i).length) := δ r.1 r.2
  have hC (r r' : (i : Fin B.length) × Fin (S i).length) (h : r = r') :
      HEq (C r) (C r') := by
    cases h
    rfl
  exact hC _ _ (refinedFlatten_index_match B S σ k).symm

/-- Refining the permuted parameter gives, after the shape cast, the permuted
refined parameter. -/
theorem refinedFlatten_parameter_eq (s : Fin B.length → ℂ) :
    (permutedShape_flatten B S σ ▸ refinedParameter Bσ Sσ vσ (permutedParameter σ s) :
      Fin (permutedShape D τ).length → ℂ) =
      permutedParameter τ (refinedParameter B S v s) := by
  funext a
  rw [shapeCastParameter_apply]
  let z (r : (i : Fin B.length) × Fin (S i).length) : ℂ := s r.1 + (v r.1 r.2 : ℂ)
  exact congrArg z (refinedFlatten_index_match B S σ
    (Fin.cast (congrArg BlockShape.length (permutedShape_flatten B S σ).symm) a)).symm

variable (π : Blocks.{uF, max uF uV} T B)

set_option maxHeartbeats 1000000 in
/-- Reindexing coarse coefficients by `σ` before refining the permuted blocks gives,
after the shape cast, the refined coefficients reindexed by the refined permutation. -/
theorem refinedFlatten_coefficient_reindex :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) (x : BlockTensor T B π),
      blockTensorShapeCast T (permutedShape_flatten B S σ) (refinedFlatten_family_eq T B S σ δ)
        (refinementCoefficientEval T Bσ Sσ (permutedBlocks σ π) δσ vσ (fun i => e (σ⁻¹ i))
          (tensorReindex π σ x)) =
      tensorReindex δD τ (refinementCoefficientEval T B S π δ v e x) := by
  let := T.topology
  intro e x
  let V := fun i j => (δ i j : Type uV)
  let Vσ := fun i j => V (σ⁻¹ i) j
  let A := Parabolic.flattenCoefficientTensor B S V
  let C := Parabolic.flattenCoefficientTensor Bσ Sσ Vσ
  let L := blockTensorShapeCast T (permutedShape_flatten B S σ)
    (refinedFlatten_family_eq T B S σ δ)
  let Q := PiTensorProduct.reindex ℂ (fun i => PiTensorProduct ℂ (V i)) σ
  let M := PiTensorProduct.reindex ℂ (fun k => (δD k : Type uV)) τ
  let E := blockRefinementEval T B S π δ v e
  let Eσ := blockRefinementEval T Bσ Sσ (permutedBlocks σ π) δσ vσ (fun i => e (σ⁻¹ i))
  let O := PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ
  change L (C (PiTensorProduct.map Eσ (O x))) = M (A (PiTensorProduct.map E x))
  have hQ : PiTensorProduct.map Eσ (O x) = Q (PiTensorProduct.map E x) :=
    PiTensorProduct.map_reindex E σ x
  rw [hQ]
  generalize PiTensorProduct.map E x = y
  let R := FiniteTensor.sigmaRegroupLinearEquiv ℂ (fun i => Fin (S i).length)
    (fun q => V q.1 q.2)
  obtain ⟨y, rfl⟩ := R.surjective y
  suffices h : (L.toLinearMap.comp (C.toLinearMap.comp Q.toLinearMap)).comp R.toLinearMap =
      (M.toLinearMap.comp A.toLinearMap).comp R.toLinearMap by
    exact LinearMap.congr_fun h y
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change L (C (Q (R (PiTensorProduct.tprod ℂ x)))) =
    M (A (R (PiTensorProduct.tprod ℂ x)))
  simp only [R, FiniteTensor.sigmaRegroupLinearEquiv_tprod, Q, PiTensorProduct.reindex_tprod,
    A, Parabolic.flattenCoefficientTensor_tprod]
  have hC := Parabolic.flattenCoefficientTensor_tprod Bσ Sσ Vσ (fun i j => x ⟨σ⁻¹ i, j⟩)
  have hM := PiTensorProduct.reindex_tprod τ (R := ℂ) (s := fun k => (δD k : Type uV))
    (fun k => x ((B.flattenBlockEquiv S).symm k))
  refine (congrArg L hC).trans (?_ : _ = M _)
  refine (blockTensorShapeCast_tprod T (permutedShape_flatten B S σ)
    (refinedFlatten_family_eq T B S σ δ) _ _ ?_).trans hM.symm
  intro k
  have hx {i j : (i : Fin B.length) × Fin (S i).length} (h : i = j) :
      HEq (x i) (x j) := by
    cases h
    rfl
  exact hx (refinedFlatten_index_match B S σ
    (Fin.cast (congrArg BlockShape.length (permutedShape_flatten B S σ).symm) k))

end Transport

section Algebra

/-- Cancel a transport of coefficients from a scalar identity. If `R (Ψ (A⁻¹ a)) = q`
and `c q = R (Ψ b)`, then `c a = A b`. -/
theorem smul_eq_of_transport {U V W X : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    (A : V ≃ₗ[ℂ] U) (Ψ : V ≃ₗ[ℂ] W) (R : W ≃ₗ[ℂ] X) {a : U} {b : V} {q : X} {c : ℂ}
    (h₁ : R (Ψ (A.symm a)) = q) (h₂ : c • q = R (Ψ b)) : c • a = A b := by
  have hb : A.symm (c • a) = b := by
    apply Ψ.injective
    apply R.injective
    rw [map_smul, map_smul, map_smul, h₁, h₂]
  rw [← hb, A.apply_symm_apply]

end Algebra

/-- Reindexing block tensors by `σ` and then by `ρ` is reindexing by `ρσ`. -/
theorem tensorReindex_reindex {D₀ : BlockShape N} (π : Blocks.{uF, uV} T D₀)
    (σ ρ : Equiv.Perm (Fin D₀.length)) (x : BlockTensor T D₀ π) :
    tensorReindex (permutedBlocks σ π) ρ (tensorReindex π σ x) = tensorReindex π (ρ * σ) x :=
  PiTensorProduct.reindex_reindex σ ρ x

/-- Compact restriction of the identity operator for a permutation equal to `1`
reindexes the block tensor by that permutation. -/
theorem compactRestriction_inducedIdentity {D₀ : BlockShape N} {π : Blocks.{uF, uV} T D₀}
    {σ : Equiv.Perm (Fin D₀.length)} (hσ : σ = 1) {s : Fin D₀.length → ℂ}
    (f : induced T D₀ π s) (k : maximalCompact T N) :
    compactRestriction (inducedIdentity π s hσ f) k =
      tensorReindex π σ (compactRestriction f k) := by
  subst σ
  have hr : tensorReindex π 1 = LinearEquiv.refl ℂ (BlockTensor T D₀ π) :=
    PiTensorProduct.reindex_refl
  exact (congrArg (fun E : BlockTensor T D₀ π ≃ₗ[ℂ] BlockTensor T D₀ π =>
    E (compactRestriction f k)) hr).symm

/-- The refinement of `ρ` on the permuted flattened blocks, moved along the shape
equality to a permutation of the flattened labels. -/
def refinedOppositePermutation (ρ : Equiv.Perm (Fin B.length)) :
    Equiv.Perm (Fin (B.flatten S).length) :=
  (permutedShape_flatten B S σ ▸ refinedPermutation (Bσ) (Sσ) ρ :
    Equiv.Perm (Fin (permutedShape D τ).length))

/-- If `ρσ = 1`, then the moved refinement of `ρ` inverts the refinement of `σ`. -/
theorem refinedOppositePermutation_mul (ρ : Equiv.Perm (Fin B.length)) (h : ρ * σ = 1) :
    refinedOppositePermutation B S σ ρ * τ = 1 :=
  Equiv.ext (refinedFlatten_permutation_mul B S σ ρ h)

/-- For `ρσ = 1`, the compact restriction of the identity operator reindexes the
block tensor first by `σ` and then by `ρ`. -/
theorem compactRestriction_inducedIdentity_mul {D₀ : BlockShape N} {π₀ : Blocks.{uF, uV} T D₀}
    {σ₀ ρ₀ : Equiv.Perm (Fin D₀.length)} (h : ρ₀ * σ₀ = 1) {x : Fin D₀.length → ℂ}
    (y : induced T D₀ π₀ x) (k : maximalCompact T N) :
    compactRestriction (inducedIdentity π₀ x h y) k =
      tensorReindex (permutedBlocks σ₀ π₀) ρ₀ (tensorReindex π₀ σ₀ (compactRestriction y k)) :=
  (compactRestriction_inducedIdentity T h y k).trans (tensorReindex_reindex T π₀ σ₀ ρ₀ _).symm

set_option maxHeartbeats 1000000 in
/-- If `c C A` is the identity operator for `ρσ = 1`, then on compact restrictions
`c C A` reindexes the block tensor first by `σ` and then by `ρ`. -/
theorem smul_compactRestriction_comp_of_eq_inducedIdentity {D₀ : BlockShape N}
    {π₀ : Blocks.{uF, uV} T D₀} {σ₀ ρ₀ : Equiv.Perm (Fin D₀.length)} (h : ρ₀ * σ₀ = 1)
    (x : Fin D₀.length → ℂ) {c : ℂ}
    (A : InducedMap T D₀ π₀ x (permutedBlocks σ₀ π₀) (permutedParameter σ₀ x))
    (C : InducedMap T (permutedShape D₀ σ₀) (permutedBlocks σ₀ π₀) (permutedParameter σ₀ x)
      (permutedBlocks (B := permutedShape D₀ σ₀) ρ₀ (permutedBlocks σ₀ π₀))
      (permutedParameter (B := permutedShape D₀ σ₀) ρ₀ (permutedParameter σ₀ x)))
    (hc : c • C.comp A = inducedIdentity π₀ x h) (y : induced T D₀ π₀ x)
    (k : maximalCompact T N) :
    c • compactRestriction (C (A y)) k =
      tensorReindex (permutedBlocks σ₀ π₀) ρ₀ (tensorReindex π₀ σ₀ (compactRestriction y k)) :=
  (congrFun (map_smul compactRestriction c (C (A y))) k).symm.trans
    ((congrArg (fun z => compactRestriction z k) (DFunLike.congr_fun hc y)).trans
      (compactRestriction_inducedIdentity_mul T h y k))

section Composite

variable (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, max uF uV} T (S i))
  (v : ∀ i, Fin (S i).length → ℝ) (ρ : Equiv.Perm (Fin B.length))

local notation "δσ" => (fun i => δ (σ⁻¹ i))
local notation "vσ" => (fun i => v (σ⁻¹ i))
local notation "δD" => Parabolic.flattenedSmoothFamily F T B S δ
local notation "πσ" => permutedBlocks (T := T) (B := B) σ π
local notation "ρf" => refinedOppositePermutation B S σ ρ
local notation "Dσ" => BlockShape.flatten (permutedShape B σ) (permutedRefinement B S σ)
local notation "δDσ" => Parabolic.flattenedSmoothFamily F T (permutedShape B σ)
  (permutedRefinement B S σ) (fun i => δ (σ⁻¹ i))
local notation "ρ₁" => refinedPermutation (permutedShape B σ) (permutedRefinement B S σ) ρ
local notation "Ψ" => blockTensorShapeCast T (permutedShape_flatten B S σ)
  (refinedFlatten_family_eq T B S σ δ)

set_option maxHeartbeats 4000000 in
/-- Pointwise composite of the refinement pullbacks. Let `P₂` be a presentation for
the refinement of `ρ` on the flattened permuted blocks whose compact restrictions
match those of `Q` through the shape transport `Ψ`. Suppose that on compact
restrictions `c Q(x') P₁(x)` reindexes by the refined permutation of `σ` and then by
the moved refinement of `ρ` (`hfine`); here `x` is the refined parameter of `s` and
`x'` its permutation. If `f₂` restricts to the reindexing of `f` by `σ` and then
`ρ`, then `c` times the pullback of `P₂` applied to the pullback of `P₁` applied
to `f` is `f₂`. -/
theorem smul_refinementPullback_apply_eq
    (e : letI := T.topology; ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
    (P₁ : RationalFamily δD (permutedBlocks τ δD) id (permutedParameter τ))
    (Q : RationalFamily (permutedBlocks τ δD)
      (permutedBlocks (B := permutedShape D τ) ρf (permutedBlocks τ δD)) id
      (permutedParameter (B := permutedShape D τ) ρf))
    (P₂ : RationalFamily δDσ (permutedBlocks ρ₁ δDσ) id (permutedParameter ρ₁))
    (s : Fin B.length → ℂ) (c : ℂ)
    (htv : ∀ (f₁ : induced T Dσ δDσ (refinedParameter (permutedShape B σ)
        (permutedRefinement B S σ) (fun i => v (σ⁻¹ i)) (permutedParameter σ s)))
      (f' : induced T (permutedShape D τ) (permutedBlocks τ δD)
        (permutedParameter τ (refinedParameter B S v s))),
      (∀ k, Ψ (compactRestriction f₁ k) = compactRestriction f' k) →
      ∀ k, tensorReindex (permutedBlocks τ δD) ρf (Ψ ((tensorReindex δDσ ρ₁).symm
          (compactRestriction (P₂.value (refinedParameter (permutedShape B σ)
            (permutedRefinement B S σ) (fun i => v (σ⁻¹ i)) (permutedParameter σ s)) f₁) k))) =
        compactRestriction (Q.value (permutedParameter τ (refinedParameter B S v s)) f') k)
    (hreg₁ : ∃ s, P₁.IsRegularAt (refinedParameter B S v s))
    (hreg₂ : ∃ s, P₂.IsRegularAt (refinedParameter (permutedShape B σ)
      (permutedRefinement B S σ) (fun i => v (σ⁻¹ i)) s))
    (hfine : ∀ (y : induced T D δD (refinedParameter B S v s)) k,
      c • compactRestriction (Q.value (permutedParameter τ (refinedParameter B S v s))
        (P₁.value (refinedParameter B S v s) y)) k =
      tensorReindex (permutedBlocks τ δD) ρf (tensorReindex δD τ (compactRestriction y k)))
    (f : induced T B π s)
    (f₂ : induced T (permutedShape (permutedShape B σ) ρ)
      (permutedBlocks (B := permutedShape B σ) ρ πσ)
      (permutedParameter (B := permutedShape B σ) ρ (permutedParameter σ s)))
    (hf₂ : ∀ k, compactRestriction f₂ k =
      tensorReindex πσ ρ (tensorReindex π σ (compactRestriction f k))) :
    c • (refinementPullback T (permutedShape B σ) (permutedRefinement B S σ) ρ πσ δσ vσ
        (fun i => e (σ⁻¹ i)) P₂ hreg₂).value (permutedParameter σ s)
      ((refinementPullback T B S σ π δ v e P₁ hreg₁).value s f) = f₂ := by
  let := T.topology
  have e₂ := refinementPullback_value_apply T Bσ Sσ ρ πσ δσ vσ (fun i => e (σ⁻¹ i)) P₂ hreg₂
    (permutedParameter σ s) ((refinementPullback T B S σ π δ v e P₁ hreg₁).value s f)
  have hk :
      c • P₂.value (refinedParameter (permutedShape B σ) (permutedRefinement B S σ)
          (fun i => v (σ⁻¹ i)) (permutedParameter σ s))
          (refinementSourceEquiv T (permutedShape B σ) (permutedRefinement B S σ) πσ δσ vσ
            (permutedParameter σ s) (fun i => e (σ⁻¹ i))
            ((refinementPullback T B S σ π δ v e P₁ hreg₁).value s f)) =
        refinementTargetEquiv T (permutedShape B σ) (permutedRefinement B S σ) ρ πσ δσ vσ
          (permutedParameter σ s) (fun i => e (σ⁻¹ i)) f₂ := by
    have hg : refinementTargetEquiv T B S σ π δ v s e
        ((refinementPullback T B S σ π δ v e P₁ hreg₁).value s f) =
        P₁.value (refinedParameter B S v s) (refinementSourceEquiv T B S π δ v s e f) := by
      rw [refinementPullback_value_apply, Representation.Equiv.apply_symm_apply]
    revert hg
    generalize (refinementPullback T B S σ π δ v e P₁ hreg₁).value s f = g
    intro hg
    apply compactRestriction_injective
    funext k
    have hΨ : ∀ z, Ψ (refinementCoefficientEval T (permutedShape B σ) (permutedRefinement B S σ)
        πσ δσ vσ (fun i => e (σ⁻¹ i)) z) = refinementTargetCoefficientEval T B S σ π δ v e z := by
      intro z
      obtain ⟨z, rfl⟩ := (tensorReindex π σ).surjective z
      exact (refinedFlatten_coefficient_reindex T B S σ δ v π e z).trans
        (refinementTargetCoefficientEval_reindex T B S σ π δ v e z).symm
    have hsrc : ∀ k, Ψ (compactRestriction (refinementSourceEquiv T (permutedShape B σ)
        (permutedRefinement B S σ) πσ δσ vσ (permutedParameter σ s) (fun i => e (σ⁻¹ i)) g) k) =
        compactRestriction (P₁.value (refinedParameter B S v s)
          (refinementSourceEquiv T B S π δ v s e f)) k := fun k =>
      (congrArg Ψ (congrFun (compactRestriction_refinementSourceEquiv T (permutedShape B σ)
        (permutedRefinement B S σ) πσ δσ vσ (fun i => e (σ⁻¹ i)) (permutedParameter σ s) g) k)).trans
        ((hΨ (compactRestriction g k)).trans
          ((congrFun (compactRestriction_refinementTargetEquiv T B S σ π δ v e s g) k).symm.trans
            (congrArg (fun y => compactRestriction y k) hg)))
    have h₁ := htv _ _ hsrc k
    have hfine' : c • compactRestriction (Q.value (permutedParameter τ (refinedParameter B S v s))
          (P₁.value (refinedParameter B S v s) (refinementSourceEquiv T B S π δ v s e f))) k =
        tensorReindex (permutedBlocks τ δD) ρf
          (Ψ (refinementCoefficientEval T (permutedShape B σ) (permutedRefinement B S σ) πσ δσ vσ
            (fun i => e (σ⁻¹ i)) (tensorReindex π σ (compactRestriction f k)))) :=
      (hfine (refinementSourceEquiv T B S π δ v s e f) k).trans (congrArg (tensorReindex (permutedBlocks τ δD) ρf)
        ((congrArg (tensorReindex δD τ)
          (congrFun (compactRestriction_refinementSourceEquiv T B S π δ v e s f) k)).trans
          (refinedFlatten_coefficient_reindex T B S σ δ v π e (compactRestriction f k)).symm))
    refine (congrFun (map_smul compactRestriction c _) k).trans ?_
    refine (smul_eq_of_transport (tensorReindex δDσ ρ₁) Ψ
      (tensorReindex (permutedBlocks τ δD) ρf) h₁ hfine').trans ?_
    refine (refinementTargetCoefficientEval_reindex T (permutedShape B σ) (permutedRefinement B S σ)
      ρ πσ δσ vσ (fun i => e (σ⁻¹ i)) (tensorReindex π σ (compactRestriction f k))).symm.trans ?_
    refine (congrArg (refinementTargetCoefficientEval T (permutedShape B σ)
      (permutedRefinement B S σ) ρ πσ δσ vσ (fun i => e (σ⁻¹ i))) (hf₂ k)).symm.trans ?_
    exact (congrFun (compactRestriction_refinementTargetEquiv T (permutedShape B σ)
      (permutedRefinement B S σ) ρ πσ δσ vσ (fun i => e (σ⁻¹ i)) (permutedParameter σ s) f₂) k).symm
  exact (congrArg (fun z => c • z) e₂).trans ((map_smul (refinementTargetEquiv T Bσ Sσ ρ πσ δσ vσ
    (permutedParameter σ s) (fun i => e (σ⁻¹ i))).symm c _).symm.trans
    ((DFunLike.congr_arg (refinementTargetEquiv T Bσ Sσ ρ πσ δσ vσ (permutedParameter σ s)
      (fun i => e (σ⁻¹ i))).symm hk).trans (Representation.Equiv.symm_apply_apply _ _)))

set_option maxHeartbeats 2000000 in
/-- **Opposite compositions through refinement.** Let `ρσ = 1`, and let each coarse
block `π_i` be identified with the normalized induction of the refined blocks
`δ_{i,j}[v_{i,j}]`. Suppose that at the refined parameter of `s` the composite of
the refined unnormalized operators for `σ` and for the moved refinement of `ρ` is
`c⁻¹` times the identity, in the form `hfine`: on compact restrictions, `c` times
the composite reindexes the block tensor by the two refined permutations. (The
lemma `smul_compactRestriction_comp_of_eq_inducedIdentity` derives this form from
an operator identity.) Then at `s` the composite of the coarse unnormalized
operators for `σ` and `ρ` is `c⁻¹` times the identity. All presentations are for the
same Haar measure, and each is regular at the point where it is evaluated. -/
theorem smul_comp_eq_inducedIdentity_of_refined [MeasurableSpace F.Carrier]
    {μ : MeasureTheory.Measure F.Carrier}
    (e : letI := T.topology; ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
    (h : ρ * σ = 1)
    (M₁ : RationalFamily π πσ id (permutedParameter σ))
    (M₂ : RationalFamily πσ (permutedBlocks (B := Bσ) ρ πσ) id
      (permutedParameter (B := Bσ) ρ))
    (P₁ : RationalFamily δD (permutedBlocks τ δD) id (permutedParameter τ))
    (Q : RationalFamily (permutedBlocks τ δD)
      (permutedBlocks (B := permutedShape D τ) ρf (permutedBlocks τ δD)) id
      (permutedParameter (B := permutedShape D τ) ρf))
    (hM₁ : IsUnnormalizedPresentation μ σ π M₁)
    (hM₂ : IsUnnormalizedPresentation (B := Bσ) μ ρ πσ M₂)
    (hP₁ : IsUnnormalizedPresentation μ τ δD P₁)
    (hQ : IsUnnormalizedPresentation (B := permutedShape D τ) μ ρf (permutedBlocks τ δD) Q)
    (s : Fin B.length → ℂ) (c : ℂ)
    (hm₁ : M₁.IsRegularAt s) (hm₂ : M₂.IsRegularAt (permutedParameter σ s))
    (hp₁ : P₁.IsRegularAt (refinedParameter B S v s))
    (hq : Q.IsRegularAt (permutedParameter τ (refinedParameter B S v s)))
    (hfine : ∀ (y : induced T D δD (refinedParameter B S v s)) k,
      c • compactRestriction (Q.value (permutedParameter τ (refinedParameter B S v s))
        (P₁.value (refinedParameter B S v s) y)) k =
      tensorReindex (permutedBlocks τ δD) ρf (tensorReindex δD τ (compactRestriction y k))) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure], (∀ i, (π i).IsAdmissible) →
      c • (M₂.value (permutedParameter σ s)).comp (M₁.value s) = inducedIdentity π s h := by
  let := T.topology
  intro _ _ hπ
  obtain ⟨P₂, hP₂, htr⟩ := exists_unnormalizedPresentation_shapeCast T
    (permutedShape_flatten B S σ) (refinedFlatten_family_eq T B S σ δ)
    (σ₁ := refinedPermutation Bσ Sσ ρ) (σ₂ := ρf) rfl μ Q hQ
  have hreg₁ := exists_regular_refinedParameter_of_unnormalized T B S σ δ v P₁ hP₁
  have hreg₂ := exists_regular_refinedParameter_of_unnormalized T Bσ Sσ ρ δσ vσ P₂ hP₂
  obtain ⟨hreg, htv⟩ := htr (refinedParameter Bσ Sσ vσ (permutedParameter σ s))
    (permutedParameter τ (refinedParameter B S v s)) (refinedFlatten_parameter_eq B S σ v s)
  have hv₁ := RationalFamily.value_eq_of_cross_eq M₁ _
    (unnormalizedPresentation_cross_eq hM₁
      (isUnnormalizedPresentation_refinementPullback T B S σ π δ v e P₁ hreg₁ hP₁ hπ) s) hm₁
    (fun h0 => hp₁ ((refinementPullback_denAt T B S σ π δ v e P₁ hreg₁ s).symm.trans h0))
  have hv₂ := RationalFamily.value_eq_of_cross_eq M₂ _
    (unnormalizedPresentation_cross_eq hM₂
      (isUnnormalizedPresentation_refinementPullback T Bσ Sσ ρ πσ δσ vσ (fun i => e (σ⁻¹ i))
        P₂ hreg₂ hP₂ (fun i => hπ (σ⁻¹ i))) (permutedParameter σ s)) hm₂
    (fun h0 => hreg.mpr hq ((refinementPullback_denAt T Bσ Sσ ρ πσ δσ vσ (fun i => e (σ⁻¹ i))
      P₂ hreg₂ (permutedParameter σ s)).symm.trans h0))
  refine DFunLike.ext _ _ fun y => ?_
  have key := smul_refinementPullback_apply_eq T B S σ π δ v ρ e P₁ Q P₂ s c htv hreg₁ hreg₂
    hfine y (inducedIdentity π s h y) (fun k => compactRestriction_inducedIdentity_mul T h y k)
  have h₂ := (DFunLike.congr_fun hv₂ (M₁.value s y)).trans
    (DFunLike.congr_arg ((refinementPullback T Bσ Sσ ρ πσ δσ vσ (fun i => e (σ⁻¹ i))
      P₂ hreg₂).value (permutedParameter σ s)) (DFunLike.congr_fun hv₁ y))
  exact (Representation.IntertwiningMap.smul_apply ..).trans
    ((congrArg (fun z => c • z) h₂).trans key)

end Composite

end Langlands.NormalizedIntertwining
