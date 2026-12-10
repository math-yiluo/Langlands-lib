import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.HarishChandraHilbertEmbeddingStatement
import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Hilbert embeddings from intertwiners of Harish-Chandra modules -/

noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace Matrix TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FrechetRepresentation.isScalarTower_real

universe u v w₁ w₂

section Hilbert

variable {G : Type v} [Group G] [TopologicalSpace G]
  (π : HilbertRepresentation.{v, w₁} G) (σ : HilbertRepresentation.{v, w₂} G)

private abbrev SumSpace := WithLp 2 (π.Space × σ.Space)

private def sumAction : G →* (SumSpace π σ →L[ℂ] SumSpace π σ) where
  toFun g := (WithLp.prodContinuousLinearEquiv 2 ℂ π.Space σ.Space).symm.toContinuousLinearMap.comp
    (((π.action g).prodMap (σ.action g)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ π.Space σ.Space).toContinuousLinearMap)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro z
    change WithLp.toLp 2 (π.action 1 z.fst, σ.action 1 z.snd) = z
    rw [map_one, map_one, one_apply_eq_self, one_apply_eq_self]
    rfl
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro z
    change WithLp.toLp 2 (π.action (g * h) z.fst, σ.action (g * h) z.snd) =
      WithLp.toLp 2 (π.action g (π.action h z.fst), σ.action g (σ.action h z.snd))
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]

private def sumRepresentation : HilbertRepresentation G where
  Space := SumSpace π σ
  action := sumAction π σ
  continuous_action := by
    have h₁ := π.continuous_action.comp
      (continuous_fst.prodMk ((WithLp.continuous_fst 2 π.Space σ.Space).comp continuous_snd))
    have h₂ := σ.continuous_action.comp
      (continuous_fst.prodMk ((WithLp.continuous_snd 2 π.Space σ.Space).comp continuous_snd))
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ π.Space σ.Space).symm.continuous.comp
      (h₁.prodMk h₂)

private theorem sumRepresentation_unitary (hπ : π.IsUnitary) (hσ : σ.IsUnitary) :
    (sumRepresentation π σ).IsUnitary := by
  intro g x y
  change ⟪π.action g x.fst, π.action g y.fst⟫_ℂ +
    ⟪σ.action g x.snd, σ.action g y.snd⟫_ℂ = ⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, y.snd⟫_ℂ
  rw [hπ, hσ]

private theorem exists_isometry_of_bounded_intertwiner
    (hπ : π.IsUnitary) (hσ : σ.IsUnitary) (hirr : π.IsIrreducible)
    (T : π.Space →L[ℂ] σ.Space) (hT : T ≠ 0)
    (hcomm : ∀ g x, T (π.action g x) = σ.action g (T x)) :
    ∃ e : π.Space →ₗᵢ[ℂ] σ.Space, ∀ g x, e (π.action g x) = σ.action g (e x) := by
  have inv_cancel (g : G) (x : π.Space) : π.action g (π.action g⁻¹ x) = x := by
    change (π.action g * π.action g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hadj (g : G) (y : σ.Space) : T.adjoint (σ.action g y) = π.action g (T.adjoint y) := by
    apply ext_inner_right ℂ
    intro x
    calc
      _ = ⟪σ.action g y, σ.action g (T (π.action g⁻¹ x))⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left, ← hcomm, inv_cancel]
      _ = ⟪y, T (π.action g⁻¹ x)⟫_ℂ := hσ _ _ _
      _ = _ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← hπ g (T.adjoint y), inv_cancel]
  have hA (g : G) : Commute (T.adjoint.comp T) (π.action g) := by
    apply ContinuousLinearMap.ext
    intro x
    change T.adjoint (T (π.action g x)) = π.action g (T.adjoint (T x))
    rw [hcomm, hadj]
  obtain ⟨c, hc⟩ := Archimedean.exists_eq_scalar_of_unitary_commute π.action hπ hirr _ hA
  have hnorm (x : π.Space) : ‖T x‖ ^ 2 = c.re * ‖x‖ ^ 2 := by
    have he : T.adjoint (T x) = c • x := congrArg (fun A : π.Space →L[ℂ] π.Space => A x) hc
    have hi : ⟪T x, T x⟫_ℂ = c * ⟪x, x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, he, inner_smul_right]
    have hr := congrArg Complex.re hi
    rw [Complex.mul_re, ← RCLike.im_eq_complex_im, inner_self_im (𝕜 := ℂ) x, mul_zero,
      sub_zero] at hr
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact hr
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hT (ContinuousLinearMap.ext h)
  have hcpos : 0 < c.re := by
    exact pos_of_mul_pos_left (hnorm x ▸ sq_pos_of_pos (norm_pos_iff.mpr hx))
      (sq_nonneg ‖x‖)
  let r := Real.sqrt c.re
  have hr : 0 < r := Real.sqrt_pos.2 hcpos
  have hrsq : r ^ 2 = c.re := Real.sq_sqrt hcpos.le
  have hTnorm (y : π.Space) : ‖T y‖ = r * ‖y‖ := by
    nlinarith [hnorm y, mul_pow r ‖y‖ 2, mul_nonneg hr.le (norm_nonneg y),
      norm_nonneg (T y)]
  let e : π.Space →ₗᵢ[ℂ] σ.Space :=
    { toLinearMap := (r⁻¹ : ℂ) • T.toLinearMap
      norm_map' := by
        intro y
        change ‖(r : ℂ)⁻¹ • T y‖ = ‖y‖
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, hTnorm,
          ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] }
  refine ⟨e, fun g x => ?_⟩
  change (r : ℂ)⁻¹ • T (π.action g x) = σ.action g ((r : ℂ)⁻¹ • T x)
  rw [hcomm, map_smul]

end Hilbert

section Graph

open Langlands.Analysis

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : HilbertRepresentation.{v, w₁} G}
  {σ : HilbertRepresentation.{v, w₂} G}

private theorem sumRepresentation_admissible (hπ : IsAdmissibleLC π.action R.maximalCompact)
    (hσ : IsAdmissibleLC σ.action R.maximalCompact) :
    IsAdmissibleLC (sumRepresentation π σ).action R.maximalCompact := by
  intro d τ hτ
  let U := intertwinersOf (π.action.comp R.maximalCompact.subtype) d τ
  let V := intertwinersOf (σ.action.comp R.maximalCompact.subtype) d τ
  let W := intertwinersOf ((sumRepresentation π σ).action.comp R.maximalCompact.subtype) d τ
  change FiniteDimensional ℂ W
  have : FiniteDimensional ℂ U := finiteDimensional_intertwinersOf R π.toFrechet hπ d τ hτ
  have : FiniteDimensional ℂ V := finiteDimensional_intertwinersOf R σ.toFrechet hσ d τ hτ
  let fstMap := (LinearMap.llcomp ℂ (Fin d → ℂ) _ _
    (WithLp.fstL 2 ℂ π.Space σ.Space).toLinearMap).comp W.subtype
  let sndMap := (LinearMap.llcomp ℂ (Fin d → ℂ) _ _
    (WithLp.sndL 2 ℂ π.Space σ.Space).toLinearMap).comp W.subtype
  let L : W →ₗ[ℂ] U := fstMap.codRestrict U
    (fun A k x => congrArg WithLp.fst (A.property k x))
  let M : W →ₗ[ℂ] V := sndMap.codRestrict V
    (fun A k x => congrArg WithLp.snd (A.property k x))
  refine FiniteDimensional.of_injective (L.prod M) fun A B h => Subtype.ext (LinearMap.ext fun x => ?_)
  apply (WithLp.equiv 2 (π.Space × σ.Space)).injective
  exact Prod.ext
    (congrArg (fun p : U × V => (p.1.val x)) h)
    (congrArg (fun p : U × V => (p.2.val x)) h)

private theorem hasLieDerivativeFrechet_sum (X : R.lieAlgebra)
    {x x' : π.Space} {y y' : σ.Space}
    (hx : HasLieDerivativeFrechet R π.toFrechet X x x')
    (hy : HasLieDerivativeFrechet R σ.toFrechet X y y') :
    HasLieDerivativeFrechet R (sumRepresentation π σ).toFrechet X
      (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (x', y')) := by
  have h := hx.prodMk_nhds hy
  exact ((WithLp.prodContinuousLinearEquiv 2 ℂ π.Space σ.Space).symm.continuous.tendsto
    _).comp h

local notation "HC" => harishChandraSpace R

local notation "ρπ" => harishChandraKAction R π.toFrechet
local notation "ρσ" => harishChandraKAction R σ.toFrechet
local notation "dπ" => harishChandraLieAction R π.toFrechet
local notation "dσ" => harishChandraLieAction R σ.toFrechet

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_hilbert_isometry_of_harishChandra_intertwiner
    (hπ : IsAdmissibleLC π.action R.maximalCompact) (hσ : IsAdmissibleLC σ.action R.maximalCompact)
    (huπ : π.IsUnitary) (huσ : σ.IsUnitary) (hirr : π.IsIrreducible)
    (T : HC π.toFrechet →ₗ[ℂ] HC σ.toFrechet) (hT : T ≠ 0)
    (hTK : ∀ k x, T (ρπ k x) = ρσ k (T x))
    (hTL : ∀ X x, T (dπ X x) = dσ X (T x)) :
    ∃ e : π.Space →ₗᵢ[ℂ] σ.Space, ∀ g x, e (π.action g x) = σ.action g (e x) := by
  have hHCπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hHCσ := isHarishChandraModuleOf_harishChandra R σ.toFrechet
  let P := sumRepresentation π σ
  have hP : IsAdmissibleLC P.action R.maximalCompact := sumRepresentation_admissible hπ hσ
  have htop := harishChandraSpace_eq_kFiniteVectors R P.toFrechet hP
  let ρP := harishChandraKAction R P.toFrechet
  let dP := harishChandraLieAction R P.toFrechet
  have hHCP := isHarishChandraModuleOf_harishChandra R P.toFrechet
  let f : HC π.toFrechet →ₗ[ℂ] P.Space :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ π.Space σ.Space).symm.toLinearEquiv.toLinearMap.comp
      ((HC π.toFrechet).subtype.prod ((HC σ.toFrechet).subtype.comp T))
  have hf (x : HC π.toFrechet) : f x = WithLp.toLp 2 (x.val, (T x).val) := rfl
  have hfK (k : R.maximalCompact) (x : HC π.toFrechet) :
      f (ρπ k x) = P.action k (f x) := by
    rw [hf, hTK, hHCπ.1, hHCσ.1]
    rfl
  let fK := f.intertwiningMap_of_isIntertwiningMap ρπ
    (P.toFrechet.linearRepresentation.comp R.maximalCompact.subtype) hfK
  let F : HC π.toFrechet →ₗ[ℂ] HC P.toFrechet := f.codRestrict _ fun x => by
    rw [htop]
    exact (hHCπ.2.2.1 x).map fK
  have hFK (k : R.maximalCompact) (x : HC π.toFrechet) :
      F (ρπ k x) = ρP k (F x) := by
    apply Subtype.ext
    exact (hfK k x).trans (hHCP.1 k (F x)).symm
  have hFLreal (X : R.lieAlgebra) (x : HC π.toFrechet) :
      F (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x) = dP ((1 : ℂ) ⊗ₜ[ℝ] X) (F x) := by
    apply Subtype.ext
    have hd := hasLieDerivativeFrechet_sum X
      (RealReductiveGroup.hasLieDerivativeFrechet_dπ hHCπ X x)
      (RealReductiveGroup.hasLieDerivativeFrechet_dπ hHCσ X (T x))
    have he := (RealReductiveGroup.hasLieDerivativeFrechet_dπ hHCP X (F x)).lieDerivativeFrechet_eq
    change f (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x) = _
    rw [hf, hTL]
    exact hd.lieDerivativeFrechet_eq.symm.trans he
  have hFL (X : R.complexLieAlgebra) (x : HC π.toFrechet) : F (dπ X x) = dP X (F x) := by
    induction X using TensorProduct.inductionOn with
    | tmul c X =>
      have he : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hFLreal]
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  let U := LinearMap.range F
  have hUK (k : R.maximalCompact) (z : HC P.toFrechet) (hz : z ∈ U) : ρP k z ∈ U := by
    obtain ⟨x, rfl⟩ := hz
    exact ⟨ρπ k x, hFK k x⟩
  have hUL (X : R.complexLieAlgebra) (z : HC P.toFrechet) (hz : z ∈ U) : dP X z ∈ U := by
    obtain ⟨x, rfl⟩ := hz
    exact ⟨dπ X x, hFL X x⟩
  let W : Submodule ℂ P.Space := (U.map (HC P.toFrechet).subtype).topologicalClosure
  have hW : IsClosed (W : Set P.Space) := Submodule.isClosed_topologicalClosure _
  have hWG : ∀ g z, z ∈ W → P.action g z ∈ W :=
    topologicalClosure_map_invariant hP hHCP U hUK hUL
  let : CompleteSpace W := hW.completeSpace_coe
  let Q := W.starProjection
  have hQ (g : G) (z : P.Space) : Q (P.action g z) = P.action g (Q z) :=
    Archimedean.starProjection_commutes_of_invariant P.action W hW hWG
      (sumRepresentation_unitary π σ huπ huσ) g z
  let j : π.Space →L[ℂ] P.Space :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ π.Space σ.Space).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℂ π.Space).prod (0 : π.Space →L[ℂ] σ.Space))
  have hj (g : G) (x : π.Space) : j (π.action g x) = P.action g (j x) := by
    change WithLp.toLp 2 (π.action g x, (0 : σ.Space)) =
      WithLp.toLp 2 (π.action g x, σ.action g 0)
    rw [map_zero]
  let B := (WithLp.fstL 2 ℂ π.Space σ.Space).comp (Q.comp j)
  let S := (WithLp.sndL 2 ℂ π.Space σ.Space).comp (Q.comp j)
  have hB (g : G) : Commute B (π.action g) := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg WithLp.fst ((congrArg Q (hj g x)).trans (hQ g (j x)))
  obtain ⟨c, hc⟩ := Archimedean.exists_eq_scalar_of_unitary_commute π.action huπ hirr B hB
  have hS (g : G) (x : π.Space) : S (π.action g x) = σ.action g (S x) :=
    congrArg WithLp.snd ((congrArg Q (hj g x)).trans (hQ g (j x)))
  refine exists_isometry_of_bounded_intertwiner π σ huπ huσ hirr S (fun hS₀ => ?_) hS
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hT (LinearMap.ext h)
  let L := (Q.comp j).toLinearMap.intertwiningMap_of_isIntertwiningMap
    (π.toFrechet.linearRepresentation.comp R.maximalCompact.subtype)
    (P.toFrechet.linearRepresentation.comp R.maximalCompact.subtype)
    (fun k a => (congrArg Q (hj k a)).trans (hQ k (j a)))
  let z : HC P.toFrechet := ⟨Q (j x.val), by
    rw [htop]
    exact x.property.1.map L⟩
  have hz : z ∈ U := by
    rw [← topologicalClosure_map_comap_eq hP hHCP U hUK]
    exact W.starProjection_apply_mem _
  obtain ⟨y, hy⟩ := hz
  have hy₁ : y.val = c • x.val :=
    (congrArg (fun a : HC P.toFrechet => a.val.fst) hy).trans
      (congrArg (fun A : π.Space →L[ℂ] π.Space => A x.val) hc)
  have hy₂ : (T y).val = 0 :=
    (congrArg (fun a : HC P.toFrechet => a.val.snd) hy).trans
      (congrArg (fun A : π.Space →L[ℂ] σ.Space => A x.val) hS₀)
  have hyx : y = c • x := Subtype.ext hy₁
  have hc₀ : c = 0 := by
    rw [hyx, map_smul, Submodule.coe_smul, smul_eq_zero] at hy₂
    exact hy₂.resolve_right (fun h => hx (Subtype.ext h))
  have hQ₀ : Q (j x.val) = 0 := by
    apply (WithLp.equiv 2 (π.Space × σ.Space)).injective
    apply Prod.ext
    · change B (x.val : π.Space) = 0
      rw [hc, hc₀, zero_smul]
      rfl
    · exact congrArg (fun A : π.Space →L[ℂ] σ.Space => A x.val) hS₀
  have hfx : f x ∈ W := Submodule.le_topologicalClosure _ ⟨F x, ⟨x, rfl⟩, rfl⟩
  have ho := W.starProjection_inner_eq_zero (j x.val) (f x) hfx
  rw [show W.starProjection = Q from rfl, hQ₀, sub_zero] at ho
  let a : π.Space := x.val
  let b : σ.Space := (T x).val
  change ⟪a, a⟫_ℂ + ⟪(0 : σ.Space), b⟫_ℂ = 0 at ho
  rw [inner_zero_left, add_zero, inner_self_eq_zero] at ho
  exact hx (by rw [show x = 0 from Subtype.ext ho, map_zero])

end Graph

/-- A nonzero Harish-Chandra module intertwiner gives an isometric Hilbert embedding
under the hypotheses of `HarishChandraHilbertEmbeddingStatement`. -/
theorem harishChandraHilbertEmbedding : HarishChandraHilbertEmbeddingStatement.{u, v, w₁, w₂} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π σ hπ hσ huπ huσ hirr T hT hTK hTL
  exact exists_hilbert_isometry_of_harishChandra_intertwiner hπ hσ huπ huσ hirr T hT hTK hTL

end Langlands.RealReductive
