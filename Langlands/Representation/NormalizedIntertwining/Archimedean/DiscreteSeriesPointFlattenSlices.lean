import Langlands.Representation.Classification.SupercuspidalTwist
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCovariant
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinementNormalization

/-!
# Flattening grouped covariant slices

For a contiguous refinement, covariance of the outer slices with values in
inner inductions implies covariance for the flattened induction.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {S : BlockRefinement B}

/-- The blocks of a contiguous refinement in their flattened order. -/
abbrev flattenedBlocks (δ : ∀ i, Blocks F (S i)) : Blocks F (B.flatten S) :=
  fun k => δ ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2

private theorem product_flattenedLevi_mem (δ : ∀ i, Blocks F (S i))
    (φ : ∀ i, (S i).Levi F → ℂ) (hφ : ∀ i, φ i ∈ leviProduct (δ i)) :
    (fun m => ∏ i, φ i (flattenedLeviProductEquiv F B S m i)) ∈
      leviProduct (flattenedBlocks δ) := by
  classical
  choose n a z hz using fun i => Submodule.mem_span_set'.mp (hφ i)
  choose w hw using fun i j => (z i j).property
  let e := B.flattenBlockEquiv S
  let wFlat (d : ∀ i, Fin (n i)) (k : Fin (B.flatten S).length) :
      (flattenedBlocks δ k).space :=
    w (e.symm k).1 (d (e.symm k).1) (e.symm k).2
  have hsum : (fun m => ∏ i, φ i (flattenedLeviProductEquiv F B S m i)) =
      ∑ d : ∀ i, Fin (n i), (∏ i, a i (d i)) • prodFun (fun k => (wFlat d k).val) := by
    funext m
    have hcoeff (i) :
        φ i (flattenedLeviProductEquiv F B S m i) =
          ∑ l, a i l * ∏ j, (w i l j).val (flattenedLeviProductEquiv F B S m i j) := by
      have h := congrFun (hz i).symm (flattenedLeviProductEquiv F B S m i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro l _
      rw [hw i l]
    simp only [hcoeff, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [prodFun, ← Equiv.prod_comp e, Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    let m' := flattenedLeviProductEquiv F B S m
    have hm : (flattenedLeviProductEquiv F B S).symm m' = m :=
      (flattenedLeviProductEquiv F B S).symm_apply_apply m
    rw [← hm, MulEquiv.apply_symm_apply]
    simp only [wFlat, flattenedLeviProductEquiv_symm_apply]
    let q := e.symm (e ⟨i, j⟩)
    change (w i (d i) j).val (m' i j) = (w q.1 (d q.1) q.2).val (m' q.1 q.2)
    have hq : q = ⟨i, j⟩ := e.symm_apply_apply _
    generalize q = q' at hq ⊢
    subst q'
    rfl
  rw [hsum, leviProduct_eq_leviSpan]
  exact Submodule.sum_mem _ fun d _ =>
    Submodule.smul_mem _ _ (prodFun_mem_leviSpan fun k => (wFlat d k).property)

private theorem flatten_grouped_slice_mem (δ : ∀ i, Blocks F (S i))
    (v : ∀ i, Fin (S i).length → ℝ) {ψ : B.Levi F → ℂ}
    (hψ : ψ ∈ leviSpan fun i => covariantFunctions (δ i) (fun j => (v i j : ℂ))) :
    (fun m : (B.flatten S).Levi F =>
      let a := flattenedLeviProductEquiv F B S m
      (∏ i, inducingCharacter (S i) (fun j => (v i j : ℂ)) (a i))⁻¹ *
        ψ (fun i => (S i).leviEmbedding F (a i))) ∈ leviProduct (flattenedBlocks δ) := by
  let T : (B.Levi F → ℂ) →ₗ[ℂ] ((B.flatten S).Levi F → ℂ) :=
    { toFun := fun ψ m =>
        let a := flattenedLeviProductEquiv F B S m
        (∏ i, inducingCharacter (S i) (fun j => (v i j : ℂ)) (a i))⁻¹ *
          ψ (fun i => (S i).leviEmbedding F (a i))
      map_add' := fun ψ φ => funext fun _ => mul_add _ _ _
      map_smul' := fun a ψ => funext fun _ => mul_left_comm _ _ _ }
  change T ψ ∈ leviProduct _
  refine leviSpan_induction (p := fun ψ => T ψ ∈ leviProduct (flattenedBlocks δ))
    (fun w hw => ?_) (by simp) (fun a b ha hb => by
      rw [map_add]
      exact Submodule.add_mem _ ha hb) (fun c a ha => by
      rw [map_smul]
      exact Submodule.smul_mem _ c ha) hψ
  have hEq : T (prodFun w) = fun m =>
      ∏ i, slice (S i) (fun j => (v i j : ℂ)) (w i) 1
        (flattenedLeviProductEquiv F B S m i) := by
    funext m
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, prodFun, slice, mul_one,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [hEq]
  exact product_flattenedLevi_mem δ _ (fun i => (hw i).2 1)

private theorem groupedSlice_unipotent_eq (δ : ∀ i, Blocks F (S i))
    (v : ∀ i, Fin (S i).length → ℝ) {ψ : B.Levi F → ℂ}
    (hψ : ψ ∈ leviSpan fun i => covariantFunctions (δ i) (fun j => (v i j : ℂ)))
    {p : B.Levi F} (hp : ∀ i, p i ∈ (S i).unipotentSubgroup F) :
    ψ p = ψ 1 := by
  refine leviSpan_induction (p := fun ψ => ψ p = ψ 1)
    (fun w hw => ?_) rfl (fun a b ha hb => by simp [ha, hb])
    (fun c a ha => by simp [ha]) hψ
  simp only [prodFun, Pi.one_apply]
  exact Finset.prod_congr rfl fun i _ => by simpa using (hw i).1 (p i) (hp i) 1

private theorem inducingCharacter_of_unipotent_blocks (s : Fin B.length → ℂ) {p : B.Levi F}
    (hp : ∀ i, p i ∈ (S i).unipotentSubgroup F) : inducingCharacter B s p = 1 := by
  unfold inducingCharacter
  refine Finset.prod_eq_one fun i _ => ?_
  simp [normalizedDeterminantAbs, (S i).determinant_eq_one_of_mem_unipotentSubgroup (hp i)]

private theorem apply_slice (s : Fin B.length → ℂ) (f : GeneralLinear N F → ℂ)
    (g : GeneralLinear N F) (m : B.Levi F) :
    f (B.leviEmbedding F m * g) = inducingCharacter B s m * slice B s f g m := by
  simp only [slice, ← mul_assoc, mul_inv_cancel₀ (inducingCharacter_ne_zero s m), one_mul]

/-- A smooth finite function with the grouped covariance conditions belongs
to the flattened normalized induction. -/
def FlattenGroupedInductionStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (_κ : CompactFactor F N) (B : BlockShape N)
    (S : BlockRefinement B) (δ : ∀ i, Blocks F (S i))
    (s : Fin B.length → ℂ) (v : ∀ i, Fin (S i).length → ℝ) (f : GeneralLinear N F → ℂ),
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f →
    f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear N F)) (unitaryCompact F N) →
    (∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g) →
    (∀ g, slice B s f g ∈ leviSpan fun i => covariantFunctions (δ i) (fun j => (v i j : ℂ))) →
    f ∈ inducedKFinite (flattenedBlocks δ) (refinedParameter B S v s)

theorem flattenGroupedInduction : FlattenGroupedInductionStatement := by
  intro F _ N κ B S δ s v f hsm hfin hU hslice
  apply smoothCovariantKFiniteInduced F N κ _ _ _ f hsm _ hfin
  constructor
  · intro u hu g
    have hu' := B.flatten_unipotentSubgroup_le S F hu
    obtain ⟨hp, hroot⟩ := (Parabolic.mem_leviPreimage_iff F B _ u).mp hu'
    let p : B.parabolic F := ⟨u, hp⟩
    let m := B.leviProjection F p
    have hm : ∀ i, m i ∈ (S i).unipotentSubgroup F :=
      (mem_refinedUnipotent F B S m).mp hroot
    obtain ⟨u', hu', he⟩ := eq_unipotent_mul_leviEmbedding p
    change f (p.val * g) = f g
    rw [he, mul_assoc, hU u' hu', apply_slice s f g m,
      inducingCharacter_of_unipotent_blocks s hm, one_mul,
      groupedSlice_unipotent_eq δ v (hslice g) hm]
    simp [slice, PrincipalSeries.inducingCharacter_one]
  · intro g
    have hEq : slice (B.flatten S) (refinedParameter B S v s) f g =
        fun m =>
          let a := flattenedLeviProductEquiv F B S m
          (∏ i, inducingCharacter (S i) (fun j => (v i j : ℂ)) (a i))⁻¹ *
            slice B s f g (fun i => (S i).leviEmbedding F (a i)) := by
      funext m
      let a := flattenedLeviProductEquiv F B S m
      have hc := refinedInducingCharacter F N B S s v a
      rw [MulEquiv.symm_apply_apply] at hc
      change (inducingCharacter _ _ m)⁻¹ * f ((B.flatten S).leviEmbedding F m * g) = _
      rw [← flattenedLeviEquiv_embedding F B S m, hc, apply_slice s f g]
      field_simp [inducingCharacter_ne_zero]
      rfl
    rw [hEq]
    exact flatten_grouped_slice_mem δ v (hslice g)

end Langlands.NormalizedIntertwining.Archimedean
