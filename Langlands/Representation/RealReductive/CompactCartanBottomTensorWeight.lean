import Langlands.Representation.RealReductive.CompactCartanLowestWeightSpectrum
import Langlands.Representation.RealReductive.CompactCartanTensorWeights

/-! # The bottom highest weight of a compact Cartan tensor product -/

noncomputable section

open Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {P Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]
  {dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F}
  {ν₀ η₀ : 𝔱 →ₗ[ℝ] ℂ}

/-- The `P`-highest weight `ν₀` occurs with multiplicity one, and every
occurring `P`-highest weight is `ν₀` plus a sum of roots from `Δ`. -/
def HasLowestCompactCartanHighestWeight (P Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (ν₀ : 𝔱 →ₗ[ℝ] ℂ)
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  Module.finrank ℂ (R.compactCartanHighestWeightSpace P d ν₀) = 1 ∧
    ∀ ν, R.compactCartanHighestWeightSpace P d ν ≠ ⊥ →
      ∃ roots : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ Δ) ∧ ν = ν₀ + roots.sum

private theorem eq_or_im_lt_of_eq_add_rootSum (X₀ : 𝔱) (hpos : ∀ α ∈ Δ, 0 < (α X₀).im)
    {η η' : 𝔱 →ₗ[ℝ] ℂ} (h : ∃ roots : List (𝔱 →ₗ[ℝ] ℂ),
      (∀ α ∈ roots, α ∈ Δ) ∧ η' = η + roots.sum) :
    η' = η ∨ (η X₀).im < (η' X₀).im := by
  obtain ⟨roots, hroots, rfl⟩ := h
  by_cases hn : roots = []
  · left
    simp [hn]
  · right
    let evalIm : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X₀
    change evalIm η < evalIm (η + roots.sum)
    rw [map_add, lt_add_iff_pos_right, map_list_sum]
    refine List.sum_pos _ ?_ (by simpa using hn)
    intro x hx
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hx
    exact hpos α (hroots α hα)

private theorem exists_weightBasis_containing {f : F}
    (hf : f ≠ 0) (hfw : f ∈ R.compactCartanWeightSpace dF η₀)
    (hspan : (⨆ η : 𝔱 →ₗ[ℝ] ℂ, R.compactCartanWeightSpace dF η) = ⊤) :
    ∃ (ι : Type s) (b : Module.Basis ι ℂ F) (wt : ι → 𝔱 →ₗ[ℝ] ℂ) (i₀ : ι),
      b i₀ = f ∧ ∀ i, b i ∈ R.compactCartanWeightSpace dF (wt i) := by
  classical
  let S : Set F := {x | ∃ η : 𝔱 →ₗ[ℝ] ℂ, x ∈ R.compactCartanWeightSpace dF η}
  have hS : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact iSup_le fun η x hx => Submodule.subset_span (show x ∈ S from ⟨η, hx⟩)
  have hsingle : LinearIndepOn ℂ id ({f} : Set F) :=
    LinearIndepOn.singleton (v := id) hf
  obtain ⟨T, hT, hfT, hST, hli⟩ := exists_linearIndepOn_id_extension hsingle
    (show ({f} : Set F) ⊆ S from Set.singleton_subset_iff.mpr ⟨η₀, hfw⟩)
  have hspanT : Submodule.span ℂ T = ⊤ :=
    top_unique (hS ▸ Submodule.span_le.mpr hST)
  let b := Module.Basis.mk hli (by
    change ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : T → F))
    rw [Subtype.range_coe, hspanT])
  have hb (i : T) : ∃ η : 𝔱 →ₗ[ℝ] ℂ, b i ∈ R.compactCartanWeightSpace dF η := by
    change (b i : F) ∈ S
    simpa [b] using hT i.2
  choose wt hwt using hb
  exact ⟨T, b, wt, ⟨f, hfT (Set.mem_singleton f)⟩, by simp [b], hwt⟩

/-- Taking the coefficient at the second factor's bottom line injects the
tensor's bottom highest weight space into the first factor's bottom highest
weight space. -/
theorem exists_injective_bottomHighestWeightMap
    (X₀ : 𝔱) (hpos : ∀ α ∈ Δ, 0 < (α X₀).im) (hP : P ⊆ Δ)
    (hV : ∀ ν, R.compactCartanHighestWeightSpace P dV ν ≠ ⊥ → (ν₀ X₀).im ≤ (ν X₀).im)
    (hF : R.HasPositiveRootShiftWeights Δ η₀ dF)
    {f : F} (hf : f ≠ 0) (hline : R.compactCartanWeightSpace dF η₀ = ℂ ∙ f) :
    ∃ p : R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) (ν₀ + η₀) →ₗ[ℂ]
      R.compactCartanHighestWeightSpace P dV ν₀, Function.Injective p := by
  classical
  have hfw : f ∈ R.compactCartanWeightSpace dF η₀ := hline.symm ▸ Submodule.mem_span_singleton_self f
  obtain ⟨ι, b, wt, i₀, hb₀, hb⟩ := R.exists_weightBasis_containing hf hfw hF.1
  have hw₀ : wt i₀ = η₀ := by
    ext X
    have hw : f ∈ R.compactCartanWeightSpace dF (wt i₀) := hb₀ ▸ hb i₀
    exact smul_left_injective (R := ℂ) hf
      ((R.mem_compactCartanWeightSpace.mp hw X).symm.trans (R.mem_compactCartanWeightSpace.mp hfw X))
  have hindex (i : ι) (hi : wt i = η₀) : i = i₀ := by
    by_contra hn
    have hiw : b i ∈ ℂ ∙ f := hline ▸ hi ▸ hb i
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hiw
    have hc := congrArg (fun y => b.repr y i) ha
    simp [← hb₀, Finsupp.single_eq_of_ne hn] at hc
  have horder (i : ι) : wt i = η₀ ∨ (η₀ X₀).im < (wt i X₀).im := by
    apply R.eq_or_im_lt_of_eq_add_rootSum X₀ hpos
    exact hF.2 _ (fun h => b.ne_zero i ((Submodule.mem_bot ℂ).mp (h ▸ hb i)))
  have hmin (i : ι) : (η₀ X₀).im ≤ (wt i X₀).im :=
    (horder i).elim (fun h => le_of_eq (by rw [h])) le_of_lt
  let e : V ⊗[ℂ] F ≃ₗ[ℂ] (ι →₀ V) := TensorProduct.equivFinsuppOfBasisRight b
  let q : V ⊗[ℂ] F →ₗ[ℂ] V := (Finsupp.lapply i₀).comp e.toLinearMap
  let S := R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) (ν₀ + η₀)
  let T := R.compactCartanHighestWeightSpace P dV ν₀
  have hq (x : S) : q x ∈ T := by
    have hm := R.tensorWeightCoord_mem_highestWeight b wt dV dF hb X₀
      (fun α hα => hpos α (hP hα)) x.2 i₀ (fun j _ => by rw [hw₀]; exact hmin j)
    simpa only [hw₀, add_sub_cancel_right, q, e, T, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply] using hm
  let p : S →ₗ[ℂ] T := (q.comp S.subtype).codRestrict T hq
  refine ⟨p, LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr ?_)⟩
  intro x hx
  apply Subtype.ext
  by_contra hn
  have hc : (e (x : V ⊗[ℂ] F)).support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => hn (e.map_eq_zero_iff.mp h))
  obtain ⟨i, hi, himin⟩ := (e (x : V ⊗[ℂ] F)).support.exists_min_image
    (fun j => (wt j X₀).im) hc
  have hiw := R.tensorWeightCoord_mem_highestWeight b wt dV dF hb X₀
    (fun α hα => hpos α (hP hα)) x.2 i himin
  have hbound := hV (ν₀ + η₀ - wt i)
    (fun h => (Finsupp.mem_support_iff.mp hi) ((Submodule.mem_bot ℂ).mp (h ▸ hiw)))
  rw [LinearMap.sub_apply, LinearMap.add_apply, Complex.sub_im, Complex.add_im] at hbound
  have hi₀ := hindex i ((horder i).resolve_right (by linarith))
  subst i
  exact (Finsupp.mem_support_iff.mp hi) (congrArg Subtype.val (LinearMap.mem_ker.mp hx))

/-- In the tensor product all highest weights are positive-root shifts of
`ν₀ + η₀`, and the highest weight space at `ν₀ + η₀` has dimension at most one. -/
theorem tensor_highestWeightSpace_finrank_le_one_and_shift [FiniteDimensional ℂ F]
    (X₀ : 𝔱) (hpos : ∀ α ∈ Δ, 0 < (α X₀).im) (hP : P ⊆ Δ)
    (hV : R.HasLowestCompactCartanHighestWeight P Δ ν₀ dV)
    (hF : R.HasPositiveRootShiftWeights Δ η₀ dF)
    {f : F} (hf : f ≠ 0) (hline : R.compactCartanWeightSpace dF η₀ = ℂ ∙ f) :
    Module.finrank ℂ (R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) (ν₀ + η₀)) ≤ 1 ∧
      ∀ ν, R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) ν ≠ ⊥ →
        ∃ roots : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ Δ) ∧ ν = ν₀ + η₀ + roots.sum := by
  classical
  constructor
  · have hbound (ν) (hν : R.compactCartanHighestWeightSpace P dV ν ≠ ⊥) :
        (ν₀ X₀).im ≤ (ν X₀).im :=
      (R.eq_or_im_lt_of_eq_add_rootSum X₀ hpos (hV.2 ν hν)).elim
        (fun h => le_of_eq (by rw [h])) le_of_lt
    obtain ⟨p, hp⟩ := R.exists_injective_bottomHighestWeightMap X₀ hpos hP hbound hF hf hline
    let _ := Module.finite_of_finrank_pos (show
      0 < Module.finrank ℂ (R.compactCartanHighestWeightSpace P dV ν₀) by rw [hV.1]; decide)
    simpa only [hV.1] using LinearMap.finrank_le_finrank_of_injective hp
  · intro ν hν
    obtain ⟨ι, _, b, wt, hb⟩ := R.exists_basis_of_compactCartanWeightSpaces_span dF hF.1
    obtain ⟨i, hi⟩ := R.exists_highestWeight_add_weight_of_tensor b wt dV dF hb X₀
      (fun α hα => hpos α (hP hα)) hν
    obtain ⟨rootsV, hv, hνV⟩ := hV.2 _ hi
    obtain ⟨rootsF, hf', hνF⟩ :=
      hF.2 (wt i) (fun h => b.ne_zero i ((Submodule.mem_bot ℂ).mp (h ▸ hb i)))
    refine ⟨rootsV ++ rootsF, fun α hα => (List.mem_append.mp hα).elim (hv α) (hf' α), ?_⟩
    calc
      ν = (ν - wt i) + wt i := (sub_add_cancel _ _).symm
      _ = ν₀ + η₀ + (rootsV ++ rootsF).sum := by rw [hνV, hνF, List.sum_append]; abel

end Langlands.RealReductive.RealReductiveGroup
