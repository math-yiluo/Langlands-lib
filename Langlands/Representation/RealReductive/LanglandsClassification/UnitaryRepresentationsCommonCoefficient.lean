import Langlands.Representation.RealReductive.Representation
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Unitary representations with a common coefficient

The orthogonal projection onto a paired orbit span gives a nonzero
intertwiner when two unitary actions share a nonzero coefficient. For
irreducible actions its polar isometry is an equivariant equivalence.
-/

noncomputable section

namespace Langlands.RealReductive

open scoped InnerProductSpace
open ContinuousLinearMap

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {π : HilbertRepresentation.{u, v} G} {π' : HilbertRepresentation.{u, w} G}

private theorem action_mul_apply (π : HilbertRepresentation G) (g h : G) (x : π.Space) :
    π.action g (π.action h x) = π.action (g * h) x := by
  rw [map_mul]
  rfl

private def unitaryAction (π : HilbertRepresentation G) (hu : π.IsUnitary) (g : G) :
    π.Space ≃ₗᵢ[ℂ] π.Space where
  toLinearEquiv :=
    { toLinearMap := (π.action g).toLinearMap
      invFun := π.action g⁻¹
      left_inv := fun x => by
        change π.action g⁻¹ (π.action g x) = x
        rw [action_mul_apply, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv := fun x => by
        change π.action g (π.action g⁻¹ x) = x
        rw [action_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self] }
  norm_map' x := by
    change ‖π.action g x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (π.action g x), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hu]

private theorem exists_intertwiner_of_common_coefficient (hu : π.IsUnitary) (hu' : π'.IsUnitary)
    (b z : π.Space) (b' z' : π'.Space)
    (hNonzero : ∃ g : G, ⟪z, π.action g b⟫_ℂ ≠ 0)
    (hCoeff : ∀ g : G, ⟪z, π.action g b⟫_ℂ = ⟪z', π'.action g b'⟫_ℂ) :
    ∃ T : π.Space →L[ℂ] π'.Space, T ≠ 0 ∧
      ∀ g x, T (π.action g x) = π'.action g (T x) := by
  let E := WithLp 2 (π.Space × π'.Space)
  let U (g : G) : E ≃ₗᵢ[ℂ] E :=
    LinearIsometryEquiv.withLpProdCongr 2 (unitaryAction π hu g) (unitaryAction π' hu' g)
  let orbit (g : G) : E := WithLp.toLp 2 (π.action g b, π'.action g b')
  let V := Submodule.span ℂ (Set.range orbit)
  let W := V.topologicalClosure
  let : CompleteSpace W := V.isClosed_topologicalClosure.completeSpace_coe
  have hOrbit (g k : G) : U g (orbit k) = orbit (g * k) := by
    change WithLp.toLp 2 (π.action g (π.action k b), π'.action g (π'.action k b')) = _
    rw [action_mul_apply, action_mul_apply]
  have hV (g : G) : V.map (U g).toLinearEquiv.toLinearMap ≤ V := by
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change U g (orbit k) ∈ V
    rw [hOrbit]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hWle (g : G) : W.map (U g).toLinearEquiv.toLinearMap ≤ W :=
    (V.topologicalClosure_map (U g).toContinuousLinearEquiv.toContinuousLinearMap).trans
      (Submodule.topologicalClosure_mono (hV g))
  have hW (g : G) : W.map (U g).toLinearEquiv.toLinearMap = W := by
    refine le_antisymm (hWle g) (fun x hx => ?_)
    refine ⟨U g⁻¹ x, hWle g⁻¹ ⟨x, hx, rfl⟩, ?_⟩
    apply (WithLp.equiv 2 (π.Space × π'.Space)).injective
    change (π.action g (π.action g⁻¹ x.fst), π'.action g (π'.action g⁻¹ x.snd)) = _
    simp only [action_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
    rfl
  have hProj (g : G) (x : E) :
      W.starProjection (U g x) = U g (W.starProjection x) := by
    have h := Submodule.starProjection_map_apply (U g) W (U g x)
    simpa only [hW g, LinearIsometryEquiv.symm_apply_apply] using h
  let inl : π.Space →L[ℂ] E :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ π.Space π'.Space).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℂ π.Space π'.Space
  let T := WithLp.sndL 2 ℂ π.Space π'.Space ∘L W.starProjection ∘L inl
  have hInl (g : G) (x : π.Space) : U g (inl x) = inl (π.action g x) := by
    change WithLp.toLp 2 (π.action g x, π'.action g 0) = WithLp.toLp 2 (π.action g x, 0)
    rw [map_zero]
  refine ⟨T, ?_, fun g x => ?_⟩
  · intro hT
    let F : E := WithLp.toLp 2 (z, -z')
    have hF : F ∈ Wᗮ := by
      change F ∈ V.topologicalClosureᗮ
      rw [Submodule.orthogonal_closure]
      have hSpan : V ≤ LinearMap.ker (innerSL ℂ F).toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨g, rfl⟩
        change ⟪z, π.action g b⟫_ℂ + ⟪-z', π'.action g b'⟫_ℂ = 0
        rw [inner_neg_left, hCoeff, add_neg_cancel]
      exact (V.mem_orthogonal' F).mpr fun x hx => hSpan hx
    have hSecond : (W.starProjection (inl z)).snd = 0 := by
      change T z = 0
      rw [hT, zero_apply]
    let p := W.starProjection (inl z)
    have hp : p ∈ W := W.starProjection_apply_mem (inl z)
    have hOrtho := (W.mem_orthogonal' F).mp hF p hp
    have hInner : ⟪inl z, W.starProjection (inl z)⟫_ℂ = 0 := by
      change ⟪z, p.fst⟫_ℂ + ⟪(0 : π'.Space), p.snd⟫_ℂ = 0
      change ⟪z, p.fst⟫_ℂ + ⟪-z', p.snd⟫_ℂ = 0 at hOrtho
      change p.snd = 0 at hSecond
      simpa only [hSecond, inner_zero_right, add_zero] using hOrtho
    have hZero : W.starProjection (inl z) = 0 := by
      have hResidual := W.starProjection_inner_eq_zero (inl z) p hp
      change ⟪inl z - p, p⟫_ℂ = 0 at hResidual
      change ⟪inl z, p⟫_ℂ = 0 at hInner
      rwa [inner_sub_left, hInner, zero_sub, neg_eq_zero, inner_self_eq_zero] at hResidual
    obtain ⟨g, hg⟩ := hNonzero
    have hgW : orbit g ∈ W := V.le_topologicalClosure (Submodule.subset_span ⟨g, rfl⟩)
    have hinlOrth := (W.starProjection_apply_eq_zero_iff.mp hZero)
    have h := (W.mem_orthogonal' (inl z)).mp hinlOrth _ hgW
    change ⟪z, π.action g b⟫_ℂ + ⟪(0 : π'.Space), π'.action g b'⟫_ℂ = 0 at h
    exact hg (by simpa only [inner_zero_left, add_zero] using h)
  · change (W.starProjection (inl (π.action g x))).snd =
      π'.action g (W.starProjection (inl x)).snd
    rw [← hInl, hProj]
    rfl

private theorem denseRange_of_intertwiner (hirr : π'.IsIrreducible)
    (T : π.Space →L[ℂ] π'.Space) (hT : T ≠ 0)
    (hIntertwines : ∀ g x, T (π.action g x) = π'.action g (T x)) : DenseRange T := by
  let V := LinearMap.range T.toLinearMap
  let W := V.topologicalClosure
  have hMap (g : G) : V.map (π'.action g).toLinearMap ≤ V := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨π.action g x, hIntertwines g x⟩
  have hinv (g : G) (y : π'.Space) (hy : y ∈ W) : π'.action g y ∈ W :=
    ((V.topologicalClosure_map (π'.action g)).trans (Submodule.topologicalClosure_mono (hMap g)))
      ⟨y, hy, rfl⟩
  have hW := (hirr.2 W V.isClosed_topologicalClosure hinv).resolve_left fun h => hT (by
    ext x
    have hx : T x ∈ W := V.le_topologicalClosure ⟨x, rfl⟩
    rwa [h, Submodule.mem_bot] at hx)
  rw [denseRange_iff_closure_range]
  change (W : Set π'.Space) = Set.univ
  rw [hW, Submodule.top_coe]

private theorem adjoint_unitaryAction (hu : π.IsUnitary) (g : G) :
    (π.action g).adjoint = π.action g⁻¹ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  have h := hu g (π.action g⁻¹ x) y
  simpa only [action_mul_apply, mul_inv_cancel, map_one, one_apply_eq_self] using h.symm

private theorem isometryEquiv_of_intertwiner (hu : π.IsUnitary) (hu' : π'.IsUnitary)
    (hirr : π.IsIrreducible) (hirr' : π'.IsIrreducible)
    (T : π.Space →L[ℂ] π'.Space) (hT : T ≠ 0)
    (hIntertwines : ∀ g x, T (π.action g x) = π'.action g (T x)) :
    ∃ e : π.Space ≃ₗᵢ[ℂ] π'.Space, ∀ g x, e (π.action g x) = π'.action g (e x) := by
  have hMap (g : G) : T ∘L π.action g = π'.action g ∘L T := ext (hIntertwines g)
  have hAdjoint (g : G) : T.adjoint ∘L π'.action g = π.action g ∘L T.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint (hMap g⁻¹)
    simpa only [adjoint_comp, adjoint_unitaryAction hu, adjoint_unitaryAction hu', inv_inv] using h.symm
  let B := T.adjoint ∘L T
  have hB : 0 ≤ B := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self T)
  let S := CFC.sqrt B
  have hS (g : G) (x : π.Space) : S (π.action g x) = π.action g (S x) := by
    have hCommute : Commute B (π.action g) := by
      change (T.adjoint ∘L T) ∘L π.action g = π.action g ∘L (T.adjoint ∘L T)
      rw [comp_assoc, hMap, ← comp_assoc, hAdjoint, comp_assoc]
    exact DFunLike.congr_fun (hCommute.cfcₙ_nnreal NNReal.sqrt).eq x
  have hSquare : S.adjoint ∘L S = B := by
    change star S * S = B
    rw [(CFC.sqrt_nonneg B).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self B hB]
  have hNorm (x : π.Space) : ‖T x‖ = ‖S x‖ := by
    rw [T.apply_norm_eq_sqrt_inner_adjoint_left, S.apply_norm_eq_sqrt_inner_adjoint_left, hSquare]
  have hSNonzero : S ≠ 0 := by
    intro h
    apply hT
    ext x
    simpa [h] using hNorm x
  have hDenseS := denseRange_of_intertwiner hirr S hSNonzero hS
  have hDenseT := denseRange_of_intertwiner hirr' T hT hIntertwines
  let e := (LinearEquiv.refl ℂ π.Space).extendOfIsometry S.toLinearMap T.toLinearMap
    hDenseS hDenseT hNorm
  have he (x : π.Space) : e (S x) = T x := LinearEquiv.extendOfIsometry_eq ..
  refine ⟨e, fun g x => hDenseS.induction_on x ?_ ?_⟩
  · exact isClosed_eq (e.continuous.comp (π.action g).continuous)
      ((π'.action g).continuous.comp e.continuous)
  · intro y
    rw [← hS, he, he, hIntertwines]

/-- A common nonzero matrix coefficient determines an irreducible unitary representation
up to an equivariant linear isometry. -/
def UnitaryRepresentationsCommonCoefficientStatement (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (π : HilbertRepresentation.{u, v} G) (π' : HilbertRepresentation.{u, w} G),
    π.IsIrreducible → π'.IsIrreducible → π.IsUnitary → π'.IsUnitary →
    ∀ (b z : π.Space) (b' z' : π'.Space),
      (∃ g : G, ⟪z, π.action g b⟫_ℂ ≠ 0) →
      (∀ g : G, ⟪z, π.action g b⟫_ℂ = ⟪z', π'.action g b'⟫_ℂ) →
      ∃ e : π.Space ≃ₗᵢ[ℂ] π'.Space, ∀ g x, e (π.action g x) = π'.action g (e x)

theorem unitaryRepresentationsCommonCoefficient :
    UnitaryRepresentationsCommonCoefficientStatement.{u, v, w} G := by
  intro π π' hirr hirr' hu hu' b z b' z' hNonzero hCoeff
  obtain ⟨T, hT, hIntertwines⟩ := exists_intertwiner_of_common_coefficient hu hu' b z b' z' hNonzero hCoeff
  exact isometryEquiv_of_intertwiner hu hu' hirr hirr' T hT hIntertwines

end Langlands.RealReductive
