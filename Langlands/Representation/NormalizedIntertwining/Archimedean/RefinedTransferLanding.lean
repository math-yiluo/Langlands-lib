import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointFlattenSlices
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedInducingCharacter
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransferPrincipalSeries

/-! # Landing of the blockwise transfer in the refined induction -/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} (C : BlockRefinement B)
  (δ : ∀ i, Blocks F (C i)) (v : ∀ i, Fin (C i).length → ℝ)

open private product_flattenedLevi_mem from Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointFlattenSlices

/-- If the coarse slice takes values in products of inner induced spaces, the flattened
slice takes values in the flattened Levi product. -/
theorem slice_flatten_mem_leviProduct (s : Fin B.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ} {g : Langlands.GeneralLinear N F}
    (hf : slice B s f g ∈ leviSpan (fun i => inducedSpace (δ i) (fun j => (v i j : ℂ)))) :
    slice (B.flatten C) (refinedParameter B C v s) f g ∈ leviProduct (flattenedBlocks (S := C) δ) := by
  let E := flattenedLeviProductEquiv F B C
  let L : (B.Levi F → ℂ) →ₗ[ℂ] ((B.flatten C).Levi F → ℂ) :=
    { toFun := fun ψ m =>
        (∏ i, inducingCharacter (C i) (fun j => (v i j : ℂ)) (E m i))⁻¹ *
          ψ (fun i => (C i).leviEmbedding F (E m i))
      map_add' a b := by funext m; exact mul_add _ _ _
      map_smul' a b := by funext m; exact mul_left_comm _ _ _ }
  have hL : slice (B.flatten C) (refinedParameter B C v s) f g = L (slice B s f g) :=
    funext (slice_flatten B C s v f g)
  rw [hL]
  refine leviSpan_induction (p := fun ψ => L ψ ∈ leviProduct (flattenedBlocks (S := C) δ))
    (fun w hw => ?_) (by simp) (fun a b ha hb => by simpa only [map_add] using add_mem ha hb)
    (fun c a ha => by simpa only [map_smul] using Submodule.smul_mem _ c ha) hf
  have he : L (prodFun w) = fun m => ∏ i, slice (C i) (fun j => (v i j : ℂ)) (w i) 1 (E m i) := by
    funext m
    change (∏ i, inducingCharacter (C i) (fun j => (v i j : ℂ)) (E m i))⁻¹ *
      (∏ i, w i ((C i).leviEmbedding F (E m i))) = _
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    simp only [slice, mul_one]
  rw [he]
  exact product_flattenedLevi_mem (S := C) δ _ (fun i => ((hw i).2 []).2 1)

/-- The outer inducing character is trivial on a product of inner unipotents. -/
theorem inducingCharacter_eq_one_of_mem_blockUnipotent (s : Fin B.length → ℂ)
    {m : B.Levi F} (hm : ∀ i, m i ∈ (C i).unipotentSubgroup F) :
    inducingCharacter B s m = 1 := by
  unfold inducingCharacter
  refine Finset.prod_eq_one fun i _ => ?_
  obtain ⟨hp, hdiag⟩ := ((C i).mem_unipotentSubgroup_iff F (m i)).mp (hm i)
  have hproj : (C i).leviProjection F ⟨m i, hp⟩ = 1 := by
    funext j
    apply Units.ext
    ext a b
    rw [(C i).leviProjection_apply]
    exact hdiag j a b
  have hdet := determinant_blockParabolic (C i) (⟨m i, hp⟩ : (C i).parabolic F)
  rw [hproj] at hdet
  have hdet' : determinant (m i) = 1 := by simpa using hdet
  simp [normalizedDeterminantAbs, hdet']

private theorem apply_leviEmbedding_blockUnipotent (s : Fin B.length → ℂ)
    {f : Langlands.GeneralLinear N F → ℂ} {g : Langlands.GeneralLinear N F}
    (hφ : slice B s f g ∈ leviSpan (fun i => inducedSpace (δ i) (fun j => (v i j : ℂ))))
    {m : B.Levi F} (hm : ∀ i, m i ∈ (C i).unipotentSubgroup F) :
    f (B.leviEmbedding F m * g) = f g := by
  have he := leviSpan_induction (p := fun φ => φ m = φ 1)
    (fun w hw => Finset.prod_congr rfl fun i _ => by
      change w i (m i) = w i 1
      simpa only [mul_one, iteratedRightDerivative, List.foldr_nil] using
        ((hw i).2 []).1 (m i) (hm i) 1)
    rfl (fun a b ha hb => congrArg₂ (· + ·) ha hb)
    (fun c a ha => congrArg (c * ·) ha) hφ
  simpa only [slice, inducingCharacter_eq_one_of_mem_blockUnipotent C s hm,
    PrincipalSeries.inducingCharacter_one, inv_one, one_mul, map_one] using he

namespace LeviTensor.TransferData

/-- Blockwise transfer to the inner `K`-finite inductions lands in the flattened
`K`-finite induction. -/
theorem transfer_mem_flattenedInduced {s : Fin B.length → ℂ} (κ : CompactFactor F N)
    (D : TransferData F B s (fun i => inducedKFinite (δ i) (fun j => (v i j : ℂ))))
    {h : Langlands.GeneralLinear N F → ℂ} (hh : h ∈ D.S) :
    D.transfer κ h ∈ inducedKFinite (flattenedBlocks (S := C) δ) (refinedParameter B C v s) := by
  apply D.transfer_mem_kFiniteFunctions κ hh
  refine ⟨D.transfer_smooth κ hh, fun Xs => ?_⟩
  obtain ⟨he, hX⟩ := D.iteratedRightDerivative_transfer κ hh Xs
  rw [he]
  have hslice := D.transfer_slice_mem_of κ
    (V' := fun i => inducedSpace (δ i) (fun j => (v i j : ℂ))) (fun _ => inf_le_left)
    (fun _ t _ hw => rightTranslation_mem_inducedSpace hw t) hX
  refine ⟨fun u hu g => ?_, fun g => slice_flatten_mem_leviProduct C δ v s (hslice g)⟩
  obtain ⟨u₀, m, hm, rfl⟩ := exists_mul_leviEmbedding_of_mem_flatten_unipotent B C hu
  rw [mul_assoc, D.transfer_unipotent κ hX u₀.2]
  exact apply_leviEmbedding_blockUnipotent C δ v s (hslice g) hm

end LeviTensor.TransferData

end Langlands.NormalizedIntertwining.Archimedean
