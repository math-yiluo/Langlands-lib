import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedDiscreteImageAtPoint

/-! # Compatibility of a change of coarse order with the flattened inducing data -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement

open GeneralLinear Geometric

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℕ)
  {C : ∀ i, BlockShape (n i + 1)} (δ : ∀ i, Blocks F (C i))
  (v : ∀ i, Fin (C i).length → ℝ) (s : Fin m → ℂ)

local notation "B₀" => segmentShape n k
local notation "P" => Equiv.Perm (Fin (∑ i, (k i + 1)))

/-- Moving refined blocks by the lift of a coarse permutation gives the corresponding
refined shape, blocks and shifted parameters. -/
theorem permuted_copyData_heq (p σ : P) (τ : Equiv.Perm (Fin (flatShape k C p).length))
    (hτ : refinedPermutation (permutedShape B₀ p) (refinement k C p) σ = τ) :
    let E := flatShape k C p
    HEq (permutedShape E τ) (flatShape k C (σ * p)) ∧
      HEq (permutedBlocks τ (copyBlocks k δ p)) (copyBlocks k δ (σ * p)) ∧
      HEq (permutedParameter (B := E) τ (copyParameter k v s p)) (copyParameter k v s (σ * p)) := by
  subst τ
  intro E
  let τ := refinedPermutation (permutedShape B₀ p) (refinement k C p) σ
  let Ep := permutedShape E τ
  let E' := flatShape k C (σ * p)
  let Dp := permutedBlocks τ (copyBlocks k δ p)
  let Dq := copyBlocks k δ (σ * p)
  let tp := permutedParameter (B := E) τ (copyParameter k v s p)
  let tq := copyParameter k v s (σ * p)
  let ep := (copyLabel k C p).symm.trans τ
  let e' := (copyLabel k C (σ * p)).symm
  have hpos (x : Label k C) : (ep x).val = (e' x).val := refinedPermutation_val k C p σ x
  have hp (x : Label k C) : copyLabel k C p (τ⁻¹ (ep x)) = x := by
    change copyLabel k C p (τ.symm (τ ((copyLabel k C p).symm x))) = x
    rw [τ.symm_apply_apply, Equiv.apply_symm_apply]
  have hq (x : Label k C) : copyLabel k C (σ * p) (e' x) = x :=
    (copyLabel k C (σ * p)).apply_symm_apply x
  have hsize (x : Label k C) : Ep.size (ep x) = E'.size (e' x) :=
    (congrArg (fun z : Label k C => (C z.1.1).size z.1.2) (hp x)).trans
      (congrArg (fun z : Label k C => (C z.1.1).size z.1.2) (hq x)).symm
  have hD (x : Label k C) : HEq (Dp (ep x)) (Dq (e' x)) :=
    (congr_arg_heq (labelBlock k δ) (hp x)).trans (congr_arg_heq (labelBlock k δ) (hq x)).symm
  have ht (x : Label k C) : tp (ep x) = tq (e' x) :=
    (congrArg (labelParameter k v s) (hp x)).trans (congrArg (labelParameter k v s) (hq x)).symm
  exact (inducingData_heq_of_labels (π := Dp) (π' := Dq) (s := tp) (s' := tq) ep e' hpos hsize hD ht).2

/-- A second lifted permutation, oriented from the intermediate flattened shape,
agrees with the quotient of the lift of the product by the lift of the first factor. -/
theorem refinedPermutation_mul_heq (p σ τ : P) :
    let p' := σ * p
    let lift (u : P) := refinedPermutation (permutedShape B₀ p) (refinement k C p) u
    HEq (refinedPermutation (permutedShape B₀ p') (refinement k C p') τ)
      (lift (τ * σ) * (lift σ)⁻¹) := by
  intro p' lift
  let D := flatShape k C p
  let D' := flatShape k C p'
  let e := (copyLabel k C p).symm
  let e' := (copyLabel k C p').symm
  have hL : D'.length = D.length := by simpa only [Fintype.card_fin] using Fintype.card_congr (e'.symm.trans e)
  apply finPermutation_heq_of_val hL
  intro j
  obtain ⟨x, rfl⟩ := e'.surjective j
  have hpos : Fin.cast hL (e' x) = lift σ (e x) :=
    Fin.ext (refinedPermutation_val k C p σ x).symm
  rw [hpos]
  change (refinedPermutation (permutedShape B₀ p') (refinement k C p') τ (e' x)).val =
    (lift (τ * σ) ((lift σ).symm (lift σ (e x)))).val
  rw [Equiv.symm_apply_apply]
  exact (refinedPermutation_val k C p' τ x).trans (refinedPermutation_val k C p (τ * σ) x).symm

end Langlands.NormalizedIntertwining.Archimedean.SegmentRefinement
