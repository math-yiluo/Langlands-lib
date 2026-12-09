import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInductionStages
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRefinedParameterTransport

/-! # Induction in stages with complex inner exponents -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric LeviTensor
open private product_flattenedLevi_mem inducingCharacter_of_unipotent_blocks apply_slice from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointFlattenSlices
open private coarseUnipotent_le_flattened slice_parabolic_compact from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInductionStages

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {R : BlockRefinement B}

theorem complexGroupedCompactSlices (δ : ∀ i, Blocks F (R i)) (s : Fin B.length → ℂ)
    (v : ∀ i, Fin (R i).length → ℂ) (κi : ∀ i, CompactFactor F (B.size i))
    (hδ : ∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep)
    (f : inducedKFinite (flattenedBlocks δ) (complexRefinedParameter B R v s))
    (k : unitaryCompact F N) :
    slice B s f.val k.val ∈ leviSpan (fun i => inducedKFinite (δ i) (v i)) := by
  let v₀ : ∀ i, Fin (R i).length → ℝ := fun _ _ => 0
  let v₀c := fun i j => (v₀ i j : ℂ)
  let t₀ := refinedParameter B R v₀ s
  let t := complexRefinedParameter B R v s
  let f₀ := changeExponents (B.flatten R) (flattenedBlocks δ) t t₀ f
  have hf₀ := groupedAdmissibleCompactSlices F N B R δ s v₀ κi hδ f₀ k
  have h := refinedParameterTransport F N B R δ s v₀c v f₀ k hf₀
  have hId : changeExponents (B.flatten R) (flattenedBlocks δ) t₀ t f₀ = f := by
    apply compactRestriction_injective t
    rw [compactRestriction_changeExponents, show compactRestriction f₀ = compactRestriction f from
      compactRestriction_changeExponents (B.flatten R) (flattenedBlocks δ) t t₀ f]
  change slice B s (changeExponents (B.flatten R) (flattenedBlocks δ) t₀ t f₀).val k.val =
    tensorOp (extendInnerParameterChange δ v₀c v) (slice B s f₀.val k.val) at h
  rw [hId] at h
  rw [h]
  refine tensorOp_mem (fun i w hw => ?_) hf₀
  rw [extendInnerParameterChange, extendLinear_apply_of_mem _ _ hw]
  exact (changeExponents (R i) (δ i) (v₀c i) (v i) ⟨w, hw⟩).property

/-- Realize each inner normalized induction as a coefficient block of the coarse shape. -/
abbrev complexGroupedInductionBlocks (δ : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ) :
    Blocks F B := fun i => normalizedInductionBlock (δ i) (v i)

private theorem flattenComplexSlice (δ : ∀ i, Blocks F (R i))
    (v : ∀ i, Fin (R i).length → ℂ) {ψ : B.Levi F → ℂ}
    (hψ : ψ ∈ leviSpan fun i => covariantFunctions (δ i) (v i)) :
    (fun m : (B.flatten R).Levi F =>
      let a := flattenedLeviProductEquiv F B R m
      (∏ i, inducingCharacter (R i) (v i) (a i))⁻¹ *
        ψ (fun i => (R i).leviEmbedding F (a i))) ∈ leviProduct (flattenedBlocks δ) := by
  let T : (B.Levi F → ℂ) →ₗ[ℂ] ((B.flatten R).Levi F → ℂ) :=
    { toFun := fun ψ m =>
        let a := flattenedLeviProductEquiv F B R m
        (∏ i, inducingCharacter (R i) (v i) (a i))⁻¹ *
          ψ (fun i => (R i).leviEmbedding F (a i))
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
      ∏ i, slice (R i) (v i) (w i) 1 (flattenedLeviProductEquiv F B R m i) := by
    funext m
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, prodFun, slice, mul_one,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [hEq]
  exact product_flattenedLevi_mem δ _ (fun i => (hw i).2 1)

private theorem complexSlice_unipotent_eq (δ : ∀ i, Blocks F (R i))
    (v : ∀ i, Fin (R i).length → ℂ) {ψ : B.Levi F → ℂ}
    (hψ : ψ ∈ leviSpan fun i => covariantFunctions (δ i) (v i))
    {p : B.Levi F} (hp : ∀ i, p i ∈ (R i).unipotentSubgroup F) :
    ψ p = ψ 1 := by
  refine leviSpan_induction (p := fun ψ => ψ p = ψ 1)
    (fun w hw => ?_) rfl (fun a b ha hb => by simp [ha, hb])
    (fun c a ha => by simp [ha]) hψ
  simp only [prodFun, Pi.one_apply]
  exact Finset.prod_congr rfl fun i _ => by simpa using (hw i).1 (p i) (hp i) 1

/-- For complex inner exponents, grouping and flattening give identical
compact-finite subspaces of functions on the ambient group. -/
def ComplexNormalizedInductionStagesStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (R : BlockRefinement B)
    (_κ : CompactFactor F N) (_κi : ∀ i, CompactFactor F (B.size i))
    (δ : ∀ i, Blocks F (R i)) (v : ∀ i, Fin (R i).length → ℂ),
    (∀ i j, IsAdmissibleGKModule ((δ i) j).gkRep) → ∀ s : Fin B.length → ℂ,
    inducedKFinite (complexGroupedInductionBlocks δ v) s =
      inducedKFinite (flattenedBlocks δ) (complexRefinedParameter B R v s)

set_option maxHeartbeats 3200000 in
theorem complexNormalizedInductionStages : ComplexNormalizedInductionStagesStatement := by
  intro F _ N B R κ κi δ v hδ s
  let π := complexGroupedInductionBlocks δ v
  let t := complexRefinedParameter B R v s
  apply le_antisymm
  · intro f hf
    have hcov : f ∈ covariantFunctions π s := hf.1.2 []
    have hslice (g : GeneralLinear N F) :
        slice B s f g ∈ leviSpan fun i => covariantFunctions (δ i) (v i) := by
      have h := hcov.2 g
      rw [leviProduct_eq_leviSpan] at h
      exact leviSpan_mono (U := fun i => (π i).space) (fun i w hw => hw.1.2 []) h
    refine smoothCovariantKFiniteInduced F N κ _ _ _ f hf.1.1 ⟨?_, ?_⟩ hf.2
    · intro u hu g
      have hu' := B.flatten_unipotentSubgroup_le R F hu
      obtain ⟨hp, hroot⟩ := (Parabolic.mem_leviPreimage_iff F B _ u).mp hu'
      let p : B.parabolic F := ⟨u, hp⟩
      let m := B.leviProjection F p
      have hm : ∀ i, m i ∈ (R i).unipotentSubgroup F :=
        (mem_refinedUnipotent F B R m).mp hroot
      obtain ⟨q, hq, he⟩ := eq_unipotent_mul_leviEmbedding p
      change f (p.val * g) = f g
      rw [he, mul_assoc, hcov.1 q hq, apply_slice s f g m,
        inducingCharacter_of_unipotent_blocks s hm, one_mul,
        complexSlice_unipotent_eq δ v (hslice g) hm]
      simp [slice, PrincipalSeries.inducingCharacter_one]
    · intro g
      have hEq : slice (B.flatten R) t f g = fun m =>
          let a := flattenedLeviProductEquiv F B R m
          (∏ i, inducingCharacter (R i) (v i) (a i))⁻¹ *
            slice B s f g (fun i => (R i).leviEmbedding F (a i)) := by
        funext m
        let a := flattenedLeviProductEquiv F B R m
        have hc := complexRefinedInducingCharacter (F := F) (B := B) (S := R) s v a
        rw [MulEquiv.symm_apply_apply] at hc
        change (inducingCharacter _ t m)⁻¹ * f ((B.flatten R).leviEmbedding F m * g) = _
        rw [← flattenedLeviEquiv_embedding F B R m, hc, apply_slice s f g]
        field_simp [inducingCharacter_ne_zero]
        rfl
      rw [show slice (B.flatten R) (complexRefinedParameter B R v s) f g = _ from hEq]
      exact flattenComplexSlice δ v (hslice g)
  · intro f hf
    have hU (u : GeneralLinear N F) (hu : u ∈ B.unipotentSubgroup F) (g : GeneralLinear N F) :
        f (u * g) = f g := (hf.1.2 []).1 u (coarseUnipotent_le_flattened B R hu) g
    have hcomp (k : unitaryCompact F N) : slice B s f k.val ∈ leviProduct π := by
      have hk := complexGroupedCompactSlices δ s v κi hδ ⟨f, hf⟩ k
      rw [leviProduct_eq_leviSpan]
      refine leviSpan_mono (fun i => ?_) hk
      change inducedKFinite (δ i) (v i) ≤ (normalizedInductionBlock (δ i) (v i)).space
      rw [← normalizedInductionBlock_kFinite F (B.size i) (R i) (δ i) (v i)]
      exact inf_le_left
    refine smoothCovariantKFiniteInduced F N κ B π s f hf.1.1 ⟨hU, fun g => ?_⟩ hf.2
    obtain ⟨p, k, rfl⟩ := exists_parabolic_mul_unitary (B := B) g
    have hk := hcomp k
    rw [slice_parabolic_compact s hU p k, leviProduct_eq_leviSpan] at ⊢
    rw [leviProduct_eq_leviSpan] at hk
    exact Submodule.smul_mem _ _ (translate_mem_leviSpan (fun i w hw => (π i).translate _ w hw) hk)

end Langlands.NormalizedIntertwining.Archimedean
