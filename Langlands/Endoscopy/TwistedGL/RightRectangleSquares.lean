import Langlands.Endoscopy.TwistedGL.RightRectangleRows

/-! # The two squares of the right rectangle -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining HarmonicAnalysis

universe u v uF uV

section Casts

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {N : ℕ}

/-- Casting along equal block data commutes with inducing block maps that agree blockwise. -/
theorem inducedCast_inducedBlockMap {B D : BlockShape N} (h : B = D)
    {ρ' ρ : Blocks.{uF, uV} T B} {τ' τ : Blocks.{uF, uV} T D} (hρ' : HEq ρ' τ') (hρ : HEq ρ τ)
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} (hst : HEq s t)
    (a : ∀ i, letI := T.topology; (ρ' i).representation.IntertwiningMap (ρ i).representation)
    (b : ∀ j, letI := T.topology; (τ' j).representation.IntertwiningMap (τ j).representation)
    (hab : ∀ i j, i.val = j.val → HEq (a i) (b j)) (f : induced T B ρ' s) :
    inducedCast T h hρ hst (inducedBlockMap a s f) =
      inducedBlockMap b t (inducedCast T h hρ' hst f) := by
  subst h
  cases hρ'
  cases hρ
  cases hst
  obtain rfl : a = b := funext fun i => eq_of_heq (hab i i rfl)
  rfl

/-- Inducing blockwise equivalences gives a bijection. -/
theorem inducedBlockMap_bijective {B : BlockShape N} {π' π : Blocks.{uF, uV} T B}
    (e : ∀ i, letI := T.topology; (π' i).representation.Equiv (π i).representation)
    (s : Fin B.length → ℂ) :
    Function.Bijective (inducedBlockMap (fun i => (e i).toIntertwiningMap) s) :=
  EquivLike.bijective (inducedBlockEquiv e s)

end Casts

section Reordering

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {D : BlockShape N} {π' π : Blocks.{uF, max uF uV} F.canonicalTopologicalData D}

theorem reorderedEquivalences_heq (r : Equiv.Perm (Fin D.length))
    (e : BlockEquivalences F.canonicalTopologicalData D π' π)
    (i : Fin (permutedShape (permutedShape D r⁻¹) r).length) (j : Fin D.length)
    (hij : i.val = j.val) :
    HEq (reorderedEquivalences F.canonicalTopologicalData D π' π e r (r⁻¹ i)).toIntertwiningMap
      (e j).toIntertwiningMap := by
  have key : ∀ k k' : Fin D.length, k = k' →
      HEq (e k).toIntertwiningMap (e k').toIntertwiningMap := by
    rintro k _ rfl
    rfl
  have hk : (r⁻¹)⁻¹ (r⁻¹ i) = j :=
    (congrArg (fun w : Equiv.Perm (Fin D.length) => w (r⁻¹ i)) (inv_inv r)).trans
      ((r.apply_symm_apply i).trans (Fin.ext hij))
  exact key _ _ hk

theorem reorderingMap_apply (s : Fin D.length → ℂ) (r : Equiv.Perm (Fin D.length))
    (R : InducedMap F.canonicalTopologicalData (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π)
      (permutedParameter r⁻¹ s)
      (permutedBlocks (B := permutedShape D r⁻¹) r (permutedBlocks r⁻¹ π))
      (permutedParameter (B := permutedShape D r⁻¹) r (permutedParameter r⁻¹ s)))
    (f : induced F.canonicalTopologicalData (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π)
      (permutedParameter r⁻¹ s)) :
    reorderingMap.{uF, uV} F D π s r R f =
      inducedCast F.canonicalTopologicalData (permutedShape_undoSort D r)
        (permutedBlocks_undoSort_heq F.canonicalTopologicalData D r π)
        (heq_of_eq (permutedParameter_undoSort D r s)) (R f) :=
  rfl

set_option maxHeartbeats 1000000 in
theorem reorderingMap_naturality (s : Fin D.length → ℂ) (r : Equiv.Perm (Fin D.length))
    (e : BlockEquivalences F.canonicalTopologicalData D π' π)
    {R : InducedMap F.canonicalTopologicalData (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π)
      (permutedParameter r⁻¹ s)
      (permutedBlocks (B := permutedShape D r⁻¹) r (permutedBlocks r⁻¹ π))
      (permutedParameter (B := permutedShape D r⁻¹) r (permutedParameter r⁻¹ s))}
    {R' : InducedMap F.canonicalTopologicalData (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π')
      (permutedParameter r⁻¹ s)
      (permutedBlocks (B := permutedShape D r⁻¹) r (permutedBlocks r⁻¹ π'))
      (permutedParameter (B := permutedShape D r⁻¹) r (permutedParameter r⁻¹ s))}
    (hR : IsNormalizedValue.{uF, uV} F ψ ν (B := permutedShape D r⁻¹) r (permutedBlocks r⁻¹ π)
      (permutedParameter (B := D) r⁻¹ s) R)
    (hR' : IsNormalizedValue.{uF, uV} F ψ ν (B := permutedShape D r⁻¹) r (permutedBlocks r⁻¹ π')
      (permutedParameter (B := D) r⁻¹ s) R')
    (f : induced F.canonicalTopologicalData (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π')
      (permutedParameter r⁻¹ s)) :
    letI := F.canonicalTopologicalData.topology
    reorderingMap.{uF, uV} F D π s r R
        (inducedBlockMap (fun i =>
          (reorderedEquivalences F.canonicalTopologicalData D π' π e r i).toIntertwiningMap)
          (permutedParameter r⁻¹ s) f) =
      inducedBlockMap (fun i => (e i).toIntertwiningMap) s
        (reorderingMap.{uF, uV} F D π' s r R' f) := by
  let := F.canonicalTopologicalData.topology
  have h := normalizedValue_naturality.{uF, uV} F ψ ν (B := permutedShape D r⁻¹) r
    (reorderedEquivalences F.canonicalTopologicalData D π' π e r) (permutedParameter r⁻¹ s)
    hR hR' f
  rw [reorderingMap_apply, reorderingMap_apply, h]
  exact inducedCast_inducedBlockMap F.canonicalTopologicalData (permutedShape_undoSort D r)
    (permutedBlocks_undoSort_heq F.canonicalTopologicalData D r π')
    (permutedBlocks_undoSort_heq F.canonicalTopologicalData D r π)
    (heq_of_eq (permutedParameter_undoSort D r s)) _ _
    (reorderedEquivalences_heq F r e) (R' f)

set_option maxHeartbeats 1000000 in
/-- The reordering operator of `π'` exists and is unique when that of `π` exists. -/
theorem isReorderingValue_existsUnique (s : Fin D.length → ℂ) (r : Equiv.Perm (Fin D.length))
    (e : BlockEquivalences F.canonicalTopologicalData D π' π)
    {A : ReorderingMap.{uF, uV} F D π s r} (hA : IsReorderingValue.{uF, uV} F D π s r ψ ν A) :
    ∃! A', IsReorderingValue.{uF, uV} F D π' s r ψ ν A' := by
  obtain ⟨R, hR, -⟩ := hA
  have hR' := isNormalizedValue_conj.{uF, uV} F ψ ν (B := permutedShape D r⁻¹) r
    (reorderedEquivalences F.canonicalTopologicalData D π' π e r) (permutedParameter r⁻¹ s) hR
  refine ⟨reorderingMap.{uF, uV} F D π' s r _, ⟨_, hR', rfl⟩, ?_⟩
  rintro A' ⟨R', hR'', rfl⟩
  rw [IsNormalizedValue.unique hR'' hR']

set_option maxHeartbeats 1000000 in
/-- The upper square: reordering commutes with the induced block equivalences. -/
theorem reordering_square (s : Fin D.length → ℂ) (r : Equiv.Perm (Fin D.length))
    (e : BlockEquivalences F.canonicalTopologicalData D π' π)
    {A : ReorderingMap.{uF, uV} F D π s r} {A' : ReorderingMap.{uF, uV} F D π' s r}
    (hA : IsReorderingValue.{uF, uV} F D π s r ψ ν A)
    (hA' : IsReorderingValue.{uF, uV} F D π' s r ψ ν A')
    (f : induced F.canonicalTopologicalData (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π')
      (permutedParameter r⁻¹ s)) :
    A (induceBlocks F.canonicalTopologicalData (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π')
        (permutedBlocks r⁻¹ π) (reorderedEquivalences F.canonicalTopologicalData D π' π e r)
        (permutedParameter (B := D) r⁻¹ s) f) =
      induceBlocks F.canonicalTopologicalData D π' π e s (A' f) := by
  obtain ⟨R, hR, rfl⟩ := hA
  obtain ⟨R', hR', rfl⟩ := hA'
  exact reorderingMap_naturality F ψ ν s r e hR hR' f

end Reordering

section Refinement

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)

/-- Regrouping inner tensors into the flattened tensor is natural in the factors. -/
theorem flattenCoefficientTensor_map (V' V : (i : Fin B.length) → Fin (S i).length → Type uV)
    [∀ i j, AddCommGroup (V' i j)] [∀ i j, Module ℂ (V' i j)]
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module ℂ (V i j)]
    (a : ∀ i j, V' i j →ₗ[ℂ] V i j)
    (x : PiTensorProduct ℂ (fun i => PiTensorProduct ℂ (V' i))) :
    Parabolic.flattenCoefficientTensor B S V
        (PiTensorProduct.map (fun i => PiTensorProduct.map (a i)) x) =
      PiTensorProduct.map (fun k => a ((B.flattenBlockEquiv S).symm k).1
          ((B.flattenBlockEquiv S).symm k).2)
        (Parabolic.flattenCoefficientTensor B S V' x) := by
  let R := FiniteTensor.sigmaRegroupLinearEquiv ℂ (fun g => Fin (S g).length)
    (fun q : Σ g, Fin (S g).length => V' q.1 q.2)
  obtain ⟨y, rfl⟩ := R.surjective x
  suffices h : (((Parabolic.flattenCoefficientTensor B S V).toLinearMap ∘ₗ
      PiTensorProduct.map (fun i => PiTensorProduct.map (a i))) ∘ₗ R.toLinearMap) =
      ((PiTensorProduct.map (fun k => a ((B.flattenBlockEquiv S).symm k).1
          ((B.flattenBlockEquiv S).symm k).2)) ∘ₗ
        (Parabolic.flattenCoefficientTensor B S V').toLinearMap) ∘ₗ R.toLinearMap by
    exact LinearMap.congr_fun h y
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro w
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, R,
    FiniteTensor.sigmaRegroupLinearEquiv_tprod, PiTensorProduct.map_tprod,
    Parabolic.flattenCoefficientTensor_tprod]

set_option backward.isDefEq.respectTransparency.types false in
theorem blockRefinementEval_productEquiv {δ' δ : ∀ g, Blocks.{uF, uV} T (S g)}
    (v : ∀ g, Fin (S g).length → ℝ)
    (e : ∀ g j, letI := T.topology; (δ' g j).representation.Equiv (δ g j).representation)
    (g : Fin B.length) (y : T.twistedProductInduced (S g) (δ' g) (v g)) :
    blockRefinementEval T B S (refinedBlocks T B S δ v) δ v (fun _ => Iso.refl _) g
        ((productEquiv T (v g) (e g)).toIntertwiningMap.toLinearMap y) =
      PiTensorProduct.map (fun j => (e g j).toIntertwiningMap.toLinearMap)
        (blockRefinementEval T B S (refinedBlocks T B S δ' v) δ' v (fun _ => Iso.refl _) g y) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (B.size g)
  have hy : (productEquiv T (v g) (e g)).toIntertwiningMap.toLinearMap y =
      productEquiv T (v g) (e g) y := rfl
  have h₁ : blockRefinementEval T B S (refinedBlocks T B S δ v) δ v (fun _ => Iso.refl _) g
      (productEquiv T (v g) (e g) y) =
        inducedEval (yEquiv T (S g) (δ g) (v g) (productEquiv T (v g) (e g) y)) 1 := by
    rw [yEquiv_eval]
    rfl
  have h₂ : blockRefinementEval T B S (refinedBlocks T B S δ' v) δ' v (fun _ => Iso.refl _) g y =
      inducedEval (yEquiv T (S g) (δ' g) (v g) y) 1 := by
    rw [yEquiv_eval]
    rfl
  rw [hy, h₁, h₂, productEquiv_apply, Representation.Equiv.apply_symm_apply,
    inducedEval_inducedBlockMap]

theorem refinementCoefficientEval_naturality {δ' δ : ∀ g, Blocks.{uF, uV} T (S g)}
    (v : ∀ g, Fin (S g).length → ℝ)
    (e : ∀ g j, letI := T.topology; (δ' g j).representation.Equiv (δ g j).representation)
    (z : BlockTensor T B (refinedBlocks T B S δ' v)) :
    refinementCoefficientEval T B S (refinedBlocks T B S δ v) δ v (fun _ => Iso.refl _)
        (PiTensorProduct.map
          (fun g => (productEquiv T (v g) (e g)).toIntertwiningMap.toLinearMap) z) =
      PiTensorProduct.map (fun k => (e ((B.flattenBlockEquiv S).symm k).1
          ((B.flattenBlockEquiv S).symm k).2).toIntertwiningMap.toLinearMap)
        (refinementCoefficientEval T B S (refinedBlocks T B S δ' v) δ' v (fun _ => Iso.refl _) z) := by
  let := T.topology
  let P := fun g => (productEquiv T (v g) (e g)).toIntertwiningMap.toLinearMap
  let E := blockRefinementEval T B S (refinedBlocks T B S δ v) δ v (fun _ => Iso.refl _)
  let E' := blockRefinementEval T B S (refinedBlocks T B S δ' v) δ' v (fun _ => Iso.refl _)
  let M := fun g => PiTensorProduct.map (R := ℂ)
    (fun j => (e g j).toIntertwiningMap.toLinearMap)
  change Parabolic.flattenCoefficientTensor B S (fun i j => (δ i j : Type uV))
      (PiTensorProduct.map E (PiTensorProduct.map P z)) =
    PiTensorProduct.map (fun k => (e ((B.flattenBlockEquiv S).symm k).1
        ((B.flattenBlockEquiv S).symm k).2).toIntertwiningMap.toLinearMap)
      (Parabolic.flattenCoefficientTensor B S (fun i j => (δ' i j : Type uV))
        (PiTensorProduct.map E' z))
  have hcomp : (fun g => E g ∘ₗ P g) = fun g => M g ∘ₗ E' g := by
    funext g
    exact LinearMap.ext fun y => blockRefinementEval_productEquiv T B S v e g y
  have hz : PiTensorProduct.map E (PiTensorProduct.map P z) =
      PiTensorProduct.map M (PiTensorProduct.map E' z) := by
    rw [← LinearMap.comp_apply (PiTensorProduct.map E), ← PiTensorProduct.map_comp, hcomp,
      PiTensorProduct.map_comp, LinearMap.comp_apply]
  rw [hz]
  exact flattenCoefficientTensor_map B S (fun g j => (δ' g j : Type uV))
    (fun g j => (δ g j : Type uV)) (fun g j => (e g j).toIntertwiningMap.toLinearMap)
    (PiTensorProduct.map E' z)

set_option maxHeartbeats 1000000 in
theorem refinementSourceEquiv_naturality {δ' δ : ∀ g, Blocks.{uF, uV} T (S g)}
    (v : ∀ g, Fin (S g).length → ℝ)
    (e : ∀ g j, letI := T.topology; (δ' g j).representation.Equiv (δ g j).representation)
    (t : Fin B.length → ℂ) (x : induced T B (refinedBlocks T B S δ' v) t) :
    refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _)
        (inducedBlockMap (fun g => (productEquiv T (v g) (e g)).toIntertwiningMap) t x) =
      inducedBlockMap (B := B.flatten S) (π := Parabolic.flattenedSmoothFamily F T B S δ')
        (π' := Parabolic.flattenedSmoothFamily F T B S δ)
        (fun k => (e ((B.flattenBlockEquiv S).symm k).1
          ((B.flattenBlockEquiv S).symm k).2).toIntertwiningMap)
        (fun k => let ij := (B.flattenBlockEquiv S).symm k; t ij.1 + (v ij.1 ij.2 : ℂ))
        (refinementSourceEquiv T B S (refinedBlocks T B S δ' v) δ' v t (fun _ => Iso.refl _) x) := by
  let := T.topology
  apply induced_ext
  intro g
  refine (refinementSourceEquiv_eval T B S (refinedBlocks T B S δ v) δ v t
    (fun _ => Iso.refl _)
    (inducedBlockMap (fun g => (productEquiv T (v g) (e g)).toIntertwiningMap) t x) g).trans ?_
  refine ((congrArg (refinementCoefficientEval T B S (refinedBlocks T B S δ v) δ v
      (fun _ => Iso.refl _))
    (inducedEval_inducedBlockMap (fun g => (productEquiv T (v g) (e g)).toIntertwiningMap)
      t x g)).trans (refinementCoefficientEval_naturality T B S v e (inducedEval x g))).trans ?_
  exact (congrArg (PiTensorProduct.map (fun k => (e ((B.flattenBlockEquiv S).symm k).1
      ((B.flattenBlockEquiv S).symm k).2).toIntertwiningMap.toLinearMap))
    (refinementSourceEquiv_eval T B S (refinedBlocks T B S δ' v) δ' v t
      (fun _ => Iso.refl _) x g)).symm

end Refinement

end Langlands.Endoscopy.TwistedGL
