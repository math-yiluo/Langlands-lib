import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedTransferLanding
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.ProductSpanPartial

/-! # Partial inner inductions of refined vectors -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  (C : BlockRefinement B) (δ : ∀ i, Blocks F (C i)) (v : ∀ i, Fin (C i).length → ℝ)

/-- In nested Levi coordinates a refined coefficient is a sum of products of
coefficients for the individual inner Levis. -/
theorem regroup_mem_productSpan {φ : (B.flatten C).Levi F → ℂ}
    (hφ : φ ∈ leviProduct (flattenedBlocks (S := C) δ)) :
    (fun m => φ ((flattenedLeviProductEquiv F B C).symm m)) ∈
      productSpan (fun i => leviProduct (δ i)) := by
  let e := B.flattenBlockEquiv C
  let E := flattenedLeviProductEquiv F B C
  induction hφ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨w, rfl⟩ := hψ
    let a (i : Fin B.length) (j : Fin (C i).length) : (δ i j).space :=
      Equiv.piCongrLeft (P := fun q : (i : Fin B.length) × Fin (C i).length =>
        ↥(δ q.1 q.2).space) e.symm w ⟨i, j⟩
    refine Submodule.subset_span ⟨fun i m => ∏ j, (a i j).val (m j),
      fun i => Submodule.subset_span ⟨a i, rfl⟩, ?_⟩
    funext m
    calc
      (∏ k, (w k).val (E.symm m k)) =
          ∏ q : (i : Fin B.length) × Fin (C i).length, (a q.1 q.2).val (m q.1 q.2) := by
        refine Fintype.prod_equiv e.symm _ _ fun k => ?_
        rw [flattenedLeviProductEquiv_symm_apply]
        have hk : a (e.symm k).1 (e.symm k).2 = w k :=
          Equiv.piCongrLeft_apply_apply (fun q : (i : Fin B.length) × Fin (C i).length =>
            ↥(δ q.1 q.2).space) e.symm w k
        rw [hk]
      _ = ∏ i, ∏ j, (a i j).val (m i j) :=
        Fintype.prod_sigma' (fun i j => (a i j).val (m i j))
  | zero => exact Submodule.zero_mem _
  | add ψ ψ' _ _ hψ hψ' => exact Submodule.add_mem _ hψ hψ'
  | smul c ψ _ hψ => exact Submodule.smul_mem _ c hψ

/-- The embedding of the product of the inner radicals lies in the refined radical. -/
theorem leviEmbedding_mem_flatten_unipotent {m : B.Levi F}
    (hm : ∀ i, m i ∈ (C i).unipotentSubgroup F) :
    B.leviEmbedding F m ∈ (B.flatten C).unipotentSubgroup F := by
  rw [← Parabolic.flattenedUnipotentComparison F N B C]
  exact (Parabolic.mem_leviPreimage_iff F B _ _).mpr
    ⟨(B.leviInParabolic F m).2, by
      change B.leviProjection F (B.leviInParabolic F m) ∈ refinedUnipotent F B C
      rw [B.leviProjection_section]
      exact (mem_refinedUnipotent F B C _).mpr hm⟩

section Partial

variable (s : Fin B.length → ℂ) (m : B.Levi F) (i : Fin B.length)

/-- The partial function of the outer Levi slice at the identity. -/
def refinedSlicePartial :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) where
  toFun f x := slice B s f 1 (Function.update m i x)
  map_add' f h := by funext x; exact mul_add _ _ _
  map_smul' c f := by funext x; exact mul_left_comm _ _ _

theorem refinedSlicePartial_apply (f : Langlands.GeneralLinear N F → ℂ)
    (x : Langlands.GeneralLinear (B.size i) F) :
    refinedSlicePartial s m i f x = slice B s f 1 (Function.update m i x) := rfl

private theorem update_mul_blockSingle (x y : Langlands.GeneralLinear (B.size i) F) :
    Function.update m i (x * y) = Function.update m i x * blockSingle i y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, Pi.mul_apply, blockSingle_same]
  · simp only [Function.update_of_ne hj, Pi.mul_apply, blockSingle_ne hj, mul_one]

private theorem update_mulSingle_mul (x y : Langlands.GeneralLinear (B.size i) F) :
    Function.update m i (y * x) = blockSingle i y * Function.update m i x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, Pi.mul_apply, blockSingle_same]
  · simp only [Function.update_of_ne hj, Pi.mul_apply, blockSingle_ne hj, one_mul]

private theorem refinedSlicePartial_eq (f : Langlands.GeneralLinear N F → ℂ) :
    refinedSlicePartial s m i f = fun x =>
      (inducingCharacter B s (Function.update m i 1))⁻¹ *
        (detCharacter F (B.size i) (-(s i + (blockHalfExponent B.size i : ℂ))) x *
          f (B.leviEmbedding F (Function.update m i 1) * B.leviEmbedding F (blockSingle i x))) := by
  funext x
  have hx : Function.update m i x = Function.update m i 1 * blockSingle i x := by
    simpa only [one_mul] using update_mul_blockSingle m i 1 x
  rw [refinedSlicePartial_apply, hx, slice, inducingCharacter_mul, mul_inv,
    inducingCharacter_blockSingle, ← detCharacter_neg, map_mul, mul_one]
  ring

private theorem refinedSlicePartial_smooth {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (refinedSlicePartial s m i f) := by
  rw [refinedSlicePartial_eq]
  exact contMDiff_const_mul_fun (contMDiff_mul_fun (contMDiff_detCharacter _ _)
    (contMDiff_comp_blockSingle i (hf.comp contMDiff_mul_left))) _

private theorem hasDerivAt_leviEmbedding_blockSingle_expCurve
    (Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F) :
    HasDerivAt (fun t => (B.leviEmbedding F (blockSingle i (LeviTensor.expCurve F Y t)) :
      Matrix (Fin N) (Fin N) F)) (blockLieEmbeddingLinear B i Y) 0 := by
  have h := (blockLieEmbeddingLinear (F := F) B i).toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt 0 ((hasDerivAt_expCurve Y).sub_const 1)
  simpa only [leviEmbedding_mulSingle_val, LinearMap.coe_toContinuousLinearMap',
    Function.comp_def, blockLieEmbeddingLinear, LinearMap.coe_mk, AddHom.coe_mk] using
    h.const_add (blockLieMatrix B 1)

private theorem rightDerivative_refinedSlicePartial {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F) :
    rightDerivative (matrixModel F (B.size i)) Y (refinedSlicePartial s m i f) =
      (rightDerivative (matrixModel F (B.size i)) Y
        (detCharacter F (B.size i) (-(s i + (blockHalfExponent B.size i : ℂ)))) 1) •
        refinedSlicePartial s m i f +
      refinedSlicePartial s m i (rightDerivative (matrixModel F N) (blockLieEmbeddingLinear B i Y) f) := by
  let χ := detCharacter F (B.size i) (-(s i + (blockHalfExponent B.size i : ℂ)))
  let c := rightDerivative (matrixModel F (B.size i)) Y χ 1
  let d := (inducingCharacter B s (Function.update m i 1))⁻¹
  let b := B.leviEmbedding F (Function.update m i 1)
  funext x
  have hχ : HasDerivAt (fun t => χ (LeviTensor.expCurve F Y t)) c 0 := by
    simpa only [one_mul] using
      LeviTensor.hasDerivAt_mul_expCurve (f := χ) (contMDiff_detCharacter _ _) 1 Y
  have hχx : HasDerivAt (fun t => χ (x * LeviTensor.expCurve F Y t)) (χ x * c) 0 := by
    simpa only [χ, detCharacter_mul] using hχ.const_mul (χ x)
  have hx := hasDerivAt_mul_curve hf (b * B.leviEmbedding F (blockSingle i x))
    (hasDerivAt_leviEmbedding_blockSingle_expCurve i Y)
    (by rw [LeviTensor.expCurve_zero]; simp [blockSingle])
  have hx' : HasDerivAt (fun t =>
      f (b * B.leviEmbedding F (blockSingle i (x * LeviTensor.expCurve F Y t))))
      (rightDerivative (matrixModel F N) (blockLieEmbeddingLinear B i Y) f
        (b * B.leviEmbedding F (blockSingle i x))) 0 := by
    simpa only [blockSingle_mul, map_mul, mul_assoc] using hx
  have h := (hχx.mul hx').const_mul d
  have he := (LeviTensor.hasDerivAt_mul_expCurve (refinedSlicePartial_smooth s m i hf) x Y).unique
    (by simpa only [refinedSlicePartial_eq, Pi.mul_apply, d, b, χ] using h)
  rw [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, refinedSlicePartial_eq, refinedSlicePartial_eq]
  simp only [LeviTensor.expCurve_zero, mul_one, χ, c]
  ring

private theorem refinedSlicePartial_mem_covariant
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ covariantFunctions (flattenedBlocks (S := C) δ) (refinedParameter B C v s)) :
    refinedSlicePartial s m i f ∈ covariantFunctions (δ i) (fun j => (v i j : ℂ)) := by
  have hsingle {u : Langlands.GeneralLinear (B.size i) F}
      (hu : u ∈ (C i).unipotentSubgroup F) :
      ∀ j, blockSingle i u j ∈ (C j).unipotentSubgroup F := by
    intro j
    by_cases hj : j = i
    · subst j
      rwa [blockSingle_same]
    · rw [blockSingle_ne hj]
      exact one_mem _
  refine ⟨fun u hu x => ?_, fun x => ?_⟩
  · simp only [refinedSlicePartial_apply, update_mulSingle_mul, slice, mul_one, map_mul,
      inducingCharacter_mul, inducingCharacter_eq_one_of_mem_blockUnipotent C s
        (hsingle hu), one_mul]
    rw [hf.1 _ (leviEmbedding_mem_flatten_unipotent C (hsingle hu))]
  · let E := flattenedLeviProductEquiv F B C
    let g := B.leviEmbedding F (Function.update m i x)
    let ψ (a : ∀ j, (C j).Levi F) :=
      slice (B.flatten C) (refinedParameter B C v s) f g (E.symm a)
    have hψ : ψ ∈ productSpan (fun j => leviProduct (δ j)) :=
      regroup_mem_productSpan C δ (hf.2 g)
    have he : slice (C i) (fun j => (v i j : ℂ)) (refinedSlicePartial s m i f) x =
        (inducingCharacter B s (Function.update m i x))⁻¹ •
          (fun b => ψ (Function.update 1 i b)) := by
      funext b
      let a : ∀ j, (C j).Levi F := Function.update 1 i b
      have ha : (fun j => (C j).leviEmbedding F (a j)) =
          blockSingle i ((C i).leviEmbedding F b) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp only [a, Function.update_self, blockSingle_same]
        · simp only [a, Function.update_of_ne hj, Pi.one_apply, map_one, blockSingle_ne hj]
      have hχ : (∏ j, inducingCharacter (C j) (fun p => (v j p : ℂ)) (a j)) =
          inducingCharacter (C i) (fun j => (v i j : ℂ)) b := by
        rw [Finset.prod_eq_single i (fun j _ hj => ?_) (fun hi => (hi (Finset.mem_univ _)).elim)]
        · simp only [a, Function.update_self]
        · simp only [a, Function.update_of_ne hj, Pi.one_apply, PrincipalSeries.inducingCharacter_one]
      change slice (C i) (fun j => (v i j : ℂ)) (refinedSlicePartial s m i f) x b =
        (inducingCharacter B s (Function.update m i x))⁻¹ *
          slice (B.flatten C) (refinedParameter B C v s) f g (E.symm a)
      rw [slice_flatten, E.apply_symm_apply, hχ, ha]
      simp only [slice, refinedSlicePartial_apply, update_mulSingle_mul, g, mul_one,
        inducingCharacter_mul, map_mul, mul_inv]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ (partial_mem_of_mem_productSpan _ _ hψ i 1)

/-- Every partial function of the outer slice of a smooth refined vector belongs
to the smooth inner induction. -/
theorem refinedSlicePartial_mem_inducedSpace {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedSpace (flattenedBlocks (S := C) δ) (refinedParameter B C v s)) :
    refinedSlicePartial s m i f ∈ inducedSpace (δ i) (fun j => (v i j : ℂ)) := by
  let S := (inducedSpace (flattenedBlocks (S := C) δ) (refinedParameter B C v s)).map
    (refinedSlicePartial s m i)
  have hS : S ≤ covariantFunctions (δ i) (fun j => (v i j : ℂ)) := by
    rintro _ ⟨h, hh, rfl⟩
    exact refinedSlicePartial_mem_covariant C δ v s m i (hh.2 [])
  have hd : ∀ h ∈ S, ∀ Y : Matrix (Fin (B.size i)) (Fin (B.size i)) F,
      rightDerivative (matrixModel F (B.size i)) Y h ∈ S := by
    rintro _ ⟨h, hh, rfl⟩ Y
    rw [rightDerivative_refinedSlicePartial s m i hh.1]
    exact S.add_mem (S.smul_mem _ (Submodule.mem_map_of_mem hh))
      (Submodule.mem_map_of_mem (rightDerivative_mem_inducedSpace hh _))
  refine ⟨refinedSlicePartial_smooth s m i hf.1, fun Xs => hS ?_⟩
  induction Xs with
  | nil => exact Submodule.mem_map_of_mem hf
  | cons Y Xs ih => exact hd _ ih Y

private theorem rightTranslation_refinedSlicePartial (f : Langlands.GeneralLinear N F → ℂ)
    {k : Langlands.GeneralLinear (B.size i) F} (hk : k ∈ unitaryCompact F (B.size i)) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) k
        (refinedSlicePartial s m i f) =
      refinedSlicePartial s m i (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (B.leviEmbedding F (blockSingle i k)) f) := by
  funext x
  change refinedSlicePartial s m i f (x * k) = _
  simp only [refinedSlicePartial_apply, slice, mul_one, update_mul_blockSingle, map_mul,
    inducingCharacter_mul, inducingCharacter_eq_one s (blockSingle_mem_leviCompact hk)]
  rfl

/-- For a compact-finite refined vector the partial functions also belong to
the compact-finite inner inductions. -/
theorem refinedSlicePartial_mem_inducedKFinite {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite (flattenedBlocks (S := C) δ) (refinedParameter B C v s)) :
    refinedSlicePartial s m i f ∈ inducedKFinite (δ i) (fun j => (v i j : ℂ)) := by
  refine ⟨refinedSlicePartial_mem_inducedSpace C δ v s m i hf.1,
    (mem_kFiniteVectors_iff _ _ _).mpr ?_⟩
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : Langlands.GeneralLinear N F) f)
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hf.2
  refine Submodule.finiteDimensional_of_le (S₂ := W.map (refinedSlicePartial s m i)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F) k.val
    (refinedSlicePartial s m i f) ∈ _
  rw [rightTranslation_refinedSlicePartial s m i f k.2]
  exact Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨⟨_, leviEmbedding_mem_unitaryCompact_of_mem (blockSingle_mem_leviCompact k.2)⟩, rfl⟩)

end Partial

end Langlands.NormalizedIntertwining.Archimedean
