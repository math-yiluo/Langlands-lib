import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointFlattenSlices
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof

/-!
# Partial slices of a contiguous refinement

A partial outer slice of a flattened induced function at a compact point
belongs to the corresponding inner normalized induced module.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {S : BlockRefinement B}

private theorem restrict_to_innerLevi (δ : ∀ i, Blocks F (S i))
    {φ : (B.flatten S).Levi F → ℂ} (hφ : φ ∈ leviProduct (flattenedBlocks δ)) (i : Fin B.length) :
    (fun p : (S i).Levi F => φ ((flattenedLeviProductEquiv F B S).symm (Pi.mulSingle i p))) ∈
      leviProduct (δ i) := by
  classical
  let e := B.flattenBlockEquiv S
  let T : ((B.flatten S).Levi F → ℂ) →ₗ[ℂ] ((S i).Levi F → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun p => (flattenedLeviProductEquiv F B S).symm (Pi.mulSingle i p))
  change T φ ∈ leviProduct _
  rw [leviProduct_eq_leviSpan] at hφ
  refine (show leviSpan (fun k => (flattenedBlocks δ k).space) ≤
    (leviProduct (δ i)).comap T from ?_) hφ
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  let pack := Equiv.piCongrLeft' (fun q : (j : Fin B.length) × Fin (S j).length =>
    (δ q.1 q.2).space) e
  obtain ⟨a, rfl⟩ := pack.surjective w
  change T (prodFun fun k => (pack a k).val) ∈ leviProduct (δ i)
  have hEq : T (prodFun fun k => (pack a k).val) =
      (∏ j ∈ Finset.univ.erase i, ∏ l, (a ⟨j, l⟩).val 1) •
        prodFun (fun l => (a ⟨i, l⟩).val) := by
    funext p
    let m : ∀ j, (S j).Levi F := Pi.mulSingle i p
    change (∏ k : Fin (B.flatten S).length, (a (e.symm k)).val
      (m (e.symm k).1 (e.symm k).2)) = _
    rw [← Equiv.prod_comp e, Fintype.prod_sigma]
    have hprod : (∏ j, ∏ l, (a (e.symm (e ⟨j, l⟩))).val
        (m (e.symm (e ⟨j, l⟩)).1 (e.symm (e ⟨j, l⟩)).2)) =
        ∏ j, ∏ l, (a ⟨j, l⟩).val (m j l) := by
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun l _ => ?_
      exact congrArg (fun q => (a q).val (m q.1 q.2)) (e.symm_apply_apply ⟨j, l⟩)
    rw [hprod]
    change (∏ j, ∏ l, (a ⟨j, l⟩).val (m j l)) =
      (∏ j ∈ Finset.univ.erase i, ∏ l, (a ⟨j, l⟩).val 1) * ∏ l, (a ⟨i, l⟩).val (p l)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      rw [show m j = 1 from Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj) _]
      rfl
    · rw [show m i = p from Pi.mulSingle_eq_same _ _]
  rw [hEq, leviProduct_eq_leviSpan]
  exact Submodule.smul_mem _ _ (prodFun_mem_leviSpan fun l => (a ⟨i, l⟩).property)

private theorem update_eq_single_mul (m : B.Levi F) (i : Fin B.length)
    (x y : GeneralLinear (B.size i) F) :
    Function.update m i (x * y) = Pi.mulSingle i x * Function.update m i y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

set_option maxHeartbeats 1500000 in
private theorem partial_slice_covariant (δ : ∀ i, Blocks F (S i))
    (s : Fin B.length → ℂ) (v : ∀ i, Fin (S i).length → ℝ)
    {f : GeneralLinear N F → ℂ}
    (hf : f ∈ covariantFunctions (flattenedBlocks δ) (refinedParameter B S v s))
    (g : GeneralLinear N F) (i : Fin B.length) (m : B.Levi F) :
    slicePartial s g i m f ∈ covariantFunctions (δ i) (fun j => (v i j : ℂ)) := by
  constructor
  · intro u hu y
    let a : B.Levi F := Pi.mulSingle i u
    let p := B.leviInParabolic F a
    have ha : a ∈ refinedUnipotent F B S := (mem_refinedUnipotent F B S a).mpr (by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [a] using hu
      · simp [a, Pi.mulSingle_eq_of_ne hj])
    have hU : B.leviEmbedding F a ∈ (B.flatten S).unipotentSubgroup F := by
      rw [← Parabolic.flattenedUnipotentComparison F N B S]
      refine (Parabolic.mem_leviPreimage_iff F B _ p.val).mpr ⟨p.property, ?_⟩
      change B.leviProjection F (B.leviInParabolic F a) ∈ refinedUnipotent F B S
      rwa [BlockShape.leviProjection_section]
    have hχ : inducingCharacter B s a = 1 := by
      rw [inducingCharacter_mulSingle]
      simp [normalizedDeterminantAbs, (S i).determinant_eq_one_of_mem_unipotentSubgroup hu]
    change slice B s f g (Function.update m i (u * y)) =
      slice B s f g (Function.update m i y)
    rw [update_eq_single_mul]
    change slice B s f g (a * Function.update m i y) = _
    simp only [slice, map_mul, inducingCharacter_mul, hχ, one_mul, mul_assoc]
    rw [hf.1 _ hU]
  · intro y
    let c := Function.update m i y
    let b := B.leviEmbedding F c * g
    let φ := slice (B.flatten S) (refinedParameter B S v s) f b
    have hφ := restrict_to_innerLevi δ (hf.2 b) i
    have hEq : slice (S i) (fun j => (v i j : ℂ)) (slicePartial s g i m f) y =
        (inducingCharacter B s c)⁻¹ •
          fun p : (S i).Levi F => φ ((flattenedLeviProductEquiv F B S).symm (Pi.mulSingle i p)) := by
      funext p
      let a : ∀ j, (S j).Levi F := Pi.mulSingle i p
      have ha : (fun j => (S j).leviEmbedding F (a j)) =
          Pi.mulSingle i ((S i).leviEmbedding F p) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [a]
        · simp [a, Pi.mulSingle_eq_of_ne hj]
      have hc := refinedInducingCharacter F N B S s v a
      have hi : (∏ j, inducingCharacter (S j) (fun l => (v j l : ℂ)) (a j)) =
          inducingCharacter (S i) (fun l => (v i l : ℂ)) p := by
        rw [Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)]
        · simp [a]
        · simp [a, Pi.mulSingle_eq_of_ne hj, PrincipalSeries.inducingCharacter_one]
      rw [ha, hi] at hc
      have he := flattenedLeviEquiv_embedding F B S ((flattenedLeviProductEquiv F B S).symm a)
      simp only [flattenedLeviEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply] at he
      change B.leviEmbedding F (fun j => (S j).leviEmbedding F (a j)) = _ at he
      rw [ha] at he
      change (inducingCharacter (S i) (fun l => (v i l : ℂ)) p)⁻¹ *
          slice B s f g (Function.update m i ((S i).leviEmbedding F p * y)) =
        (inducingCharacter B s c)⁻¹ * φ ((flattenedLeviProductEquiv F B S).symm a)
      have hupdate : Function.update m i ((S i).leviEmbedding F p * y) =
          Pi.mulSingle i ((S i).leviEmbedding F p) * c := update_eq_single_mul m i _ _
      rw [hupdate]
      simp only [slice, φ, b, inducingCharacter_mul, map_mul, mul_assoc]
      rw [hc, ← he]
      field_simp [inducingCharacter_ne_zero]
    rw [hEq]
    exact Submodule.smul_mem _ _ hφ

private theorem partial_slice_smooth (s : Fin B.length → ℂ) {f : GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (k : unitaryCompact F N) (i : Fin B.length) (m : B.Levi F) :
    ContMDiff (matrixModel F (B.size i)) 𝓘(ℝ, ℂ) ∞ (slicePartial s k.val i m f) := by
  let a := Function.update m i 1
  let g : GeneralLinear N F → ℂ := fun y => f (B.leviEmbedding F a * y)
  have hg : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ g := hf.comp contMDiff_mul_left
  have h := contMDiff_slice_mulSingle s hg k.property i
  have he : slicePartial s k.val i m f =
      (inducingCharacter B s a)⁻¹ • fun y => slice B s g k.val (Pi.mulSingle i y) := by
    funext x
    change slice B s f k.val (Function.update m i x) = _
    have hx : Function.update m i x = a * Pi.mulSingle i x := by
      simpa only [one_mul] using PrincipalSeries.update_mul_mulSingle m i 1 x
    rw [hx]
    simp only [slice, g, Pi.smul_apply, smul_eq_mul, inducingCharacter_mul, map_mul, mul_assoc]
    ring
  rw [he]
  exact contMDiff_const_mul_fun h _

private theorem partial_slice_finite (s : Fin B.length → ℂ) {f : GeneralLinear N F → ℂ}
    (hf : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear N F))
      (unitaryCompact F N)) (k : unitaryCompact F N) (i : Fin B.length) (m : B.Levi F) :
    slicePartial s k.val i m f ∈ kFiniteVectors
      (Whittaker.rightTranslation ℂ (GeneralLinear (B.size i) F)) (unitaryCompact F (B.size i)) := by
  let T := slicePartial s k.val i m
  let W := Submodule.span ℂ (Set.range fun x : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (GeneralLinear N F) x.val f)
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hf
  apply (mem_kFiniteVectors_iff _ _ _).mpr
  apply Submodule.finiteDimensional_of_le (S₂ := W.map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  let a : leviCompact F B := ⟨Pi.mulSingle i u.val, blockSingle_mem_leviCompact u.property⟩
  let k' := k⁻¹ * compactLeviInclusion B a * k
  refine ⟨Whittaker.rightTranslation ℂ (GeneralLinear N F) k'.val f,
    Submodule.subset_span ⟨k', rfl⟩, ?_⟩
  funext x
  change slice B s (fun y => f (y * k'.val)) k.val (Function.update m i x) =
    slice B s f k.val (Function.update m i (x * u.val))
  rw [PrincipalSeries.update_mul_mulSingle, slice, slice, map_mul, inducingCharacter_mul,
    inducingCharacter_eq_one s a.property, mul_one]
  congr 2
  simp only [mul_assoc]
  change _ * (k.val * k'.val) = _ * (B.leviEmbedding F a.val * k.val)
  have hk' : k'.val = k.val⁻¹ * B.leviEmbedding F a.val * k.val := rfl
  rw [hk']
  group

/-- In the flattened induction, restriction to one outer slice variable at a
compact point yields a `K`-finite vector of the corresponding inner induction. -/
def GroupedPartialSliceStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ i, Blocks F (S i)) (s : Fin B.length → ℂ) (v : ∀ i, Fin (S i).length → ℝ)
    (f : inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s))
    (k : unitaryCompact F N) (i : Fin B.length) (m : B.Levi F)
    (_κ : CompactFactor F (B.size i)),
    slicePartial s k.val i m f.val ∈ inducedKFinite (δ i) (fun j => (v i j : ℂ))

theorem groupedPartialSlice : GroupedPartialSliceStatement := by
  intro F _ N B S δ s v f k i m κ
  exact smoothCovariantKFiniteInduced F (B.size i) κ (S i) (δ i) _ _
    (partial_slice_smooth s f.property.1.1 k i m)
    (partial_slice_covariant δ s v (f.property.1.2 []) k.val i m)
    (partial_slice_finite s f.property.2 k i m)

end Langlands.NormalizedIntertwining.Archimedean
