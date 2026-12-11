import Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight

/-! # The bottom coefficient of a compact highest weight tensor -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive

variable {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

/-- Take the coefficient of a right-factor basis vector in a tensor. -/
def tensorWeightCoordinate {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℂ F) (i : ι) :
    V ⊗[ℂ] F →ₗ[ℂ] V :=
  (Finsupp.lapply i).comp (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap

theorem tensorWeightCoordinate_tmul {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℂ F)
    (i : ι) (x : V) (f : F) :
    tensorWeightCoordinate b i (x ⊗ₜ[ℂ] f) = b.repr f i • x :=
  TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply _ _ _ _

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {P Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F}
  {ν₀ η₀ : 𝔱 →ₗ[ℝ] ℂ}

open private exists_weightBasis_containing eq_or_im_lt_of_eq_add_rootSum from
  Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight

open private weightCoord_cartan from
  Langlands.Representation.RealReductive.CompactCartanTensorWeights

private theorem tensorWeightCoordinate_tensorMap_apply {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι ℂ F) (wt : ι → 𝔱 →ₗ[ℝ] ℂ)
    (hb : ∀ i, b i ∈ R.compactCartanWeightSpace dF (wt i))
    (i : ι) (hi : ∀ j, wt j = wt i → j = i)
    (U : Module.End ℂ V) (T : Module.End ℂ F)
    (hT : ∀ η : 𝔱 →ₗ[ℝ] ℂ,
      Set.MapsTo T (R.compactCartanWeightSpace dF η) (R.compactCartanWeightSpace dF η))
    {a : ℂ} (ha : T (b i) = a • b i) (x : V ⊗[ℂ] F) :
    tensorWeightCoordinate b i (TensorProduct.map U T x) = a • U (tensorWeightCoordinate b i x) := by
  have hc : (b.coord i).comp T = a • b.coord i := by
    apply b.ext
    intro j
    by_cases hj : j = i
    · subst j
      rw [LinearMap.comp_apply, ha, map_smul, LinearMap.smul_apply]
    · have hzero : b.repr (T (b j)) i = 0 := by
        by_contra hn
        apply hj (hi j ?_)
        ext X
        have h := weightCoord_cartan R b wt dF hb X i (T (b j))
        rw [R.mem_compactCartanWeightSpace.mp (hT (wt j) (hb j)) X, map_smul] at h
        exact mul_right_cancel₀ hn h
      change b.repr (T (b j)) i = a • b.repr (b j) i
      simp [hzero, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hj]
  have he : (tensorWeightCoordinate b i).comp (TensorProduct.map U T) =
      a • U.comp (tensorWeightCoordinate b i) := by
    apply TensorProduct.ext'
    intro y f
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, tensorWeightCoordinate_tmul, map_smul,
      LinearMap.smul_apply, smul_smul]
    congr 1
    exact LinearMap.congr_fun hc f
  exact LinearMap.congr_fun he x

/-- The bottom coefficient is injective on the bottom highest weight space.
On the right factor, a weight-preserving operator acts on this coefficient
by its scalar on the bottom weight line. -/
theorem exists_bottomTensorWeightCoordinate (X₀ : 𝔱) (hpos : ∀ α ∈ Δ, 0 < (α X₀).im) (hP : P ⊆ Δ)
    (hV : R.HasLowestCompactCartanHighestWeight P Δ ν₀ dV)
    (hF : R.HasPositiveRootShiftWeights Δ η₀ dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF η₀ = ℂ ∙ f) :
    let W := R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) (ν₀ + η₀)
    let V₀ := R.compactCartanHighestWeightSpace P dV ν₀
    ∃ q : V ⊗[ℂ] F →ₗ[ℂ] V, Set.InjOn q W ∧ Set.MapsTo q W V₀ ∧
      ∀ (U : Module.End ℂ V) (T : Module.End ℂ F)
        (_ : ∀ η : 𝔱 →ₗ[ℝ] ℂ,
          Set.MapsTo T (R.compactCartanWeightSpace dF η) (R.compactCartanWeightSpace dF η))
        (a : ℂ) (_ : T f = a • f) (x : V ⊗[ℂ] F),
        q (TensorProduct.map U T x) = a • U (q x) := by
  classical
  have hfw : f ∈ R.compactCartanWeightSpace dF η₀ := hline.symm ▸ Submodule.mem_span_singleton_self f
  obtain ⟨ι, b, wt, i, hbi, hb⟩ := exists_weightBasis_containing R hf hfw hF.1
  have hwi : wt i = η₀ := by
    ext X
    have hw : f ∈ R.compactCartanWeightSpace dF (wt i) := hbi ▸ hb i
    exact smul_left_injective (R := ℂ) hf
      ((R.mem_compactCartanWeightSpace.mp hw X).symm.trans (R.mem_compactCartanWeightSpace.mp hfw X))
  have hindex (j : ι) (hj : wt j = η₀) : j = i := by
    by_contra hn
    have hmem : b j ∈ ℂ ∙ f := hline ▸ hj ▸ hb j
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have he := congrArg (fun y => b.repr y j) ha
    simp [← hbi, Finsupp.single_eq_of_ne hn] at he
  have horder (j : ι) : wt j = η₀ ∨ (η₀ X₀).im < (wt j X₀).im :=
    eq_or_im_lt_of_eq_add_rootSum R X₀ hpos
      (hF.2 _ (fun h => b.ne_zero j ((Submodule.mem_bot ℂ).mp (h ▸ hb j))))
  have hbound (ν) (hν : R.compactCartanHighestWeightSpace P dV ν ≠ ⊥) :
      (ν₀ X₀).im ≤ (ν X₀).im :=
    (eq_or_im_lt_of_eq_add_rootSum R X₀ hpos (hV.2 ν hν)).elim
      (fun h => le_of_eq (by rw [h])) le_of_lt
  let e : V ⊗[ℂ] F ≃ₗ[ℂ] (ι →₀ V) := TensorProduct.equivFinsuppOfBasisRight b
  let W := R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) (ν₀ + η₀)
  let q : V ⊗[ℂ] F →ₗ[ℂ] V := tensorWeightCoordinate b i
  have hq (x : V ⊗[ℂ] F) (hx : x ∈ W) :
      q x ∈ R.compactCartanHighestWeightSpace P dV ν₀ := by
    have hm := R.tensorWeightCoord_mem_highestWeight b wt dV dF hb X₀
      (fun α hα => hpos α (hP hα)) hx i (fun j _ => by
        rw [hwi]
        exact (horder j).elim (fun h => le_of_eq (by rw [h])) le_of_lt)
    change e x i ∈ _
    simpa only [hwi, add_sub_cancel_right] using hm
  have hinj (x : V ⊗[ℂ] F) (hx : x ∈ W) (hqx : q x = 0) : x = 0 := by
    by_contra hn
    have hc : (e x).support.Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun h => hn (e.map_eq_zero_iff.mp h))
    obtain ⟨j, hj, hjmin⟩ := (e x).support.exists_min_image (fun k => (wt k X₀).im) hc
    have hjw := R.tensorWeightCoord_mem_highestWeight b wt dV dF hb X₀
      (fun α hα => hpos α (hP hα)) hx j hjmin
    have hh := hbound (ν₀ + η₀ - wt j)
      (fun h => (Finsupp.mem_support_iff.mp hj) ((Submodule.mem_bot ℂ).mp (h ▸ hjw)))
    rw [LinearMap.sub_apply, LinearMap.add_apply, Complex.sub_im, Complex.add_im] at hh
    have hji := hindex j ((horder j).resolve_right (by linarith))
    exact (Finsupp.mem_support_iff.mp (hji ▸ hj)) hqx
  refine ⟨q, ?_, hq, ?_⟩
  · intro x hx y hy he
    exact sub_eq_zero.mp (hinj (x - y) (W.sub_mem hx hy) (by rw [map_sub, he, sub_self]))
  · intro U T hT a ha x
    apply R.tensorWeightCoordinate_tensorMap_apply b wt hb i
      (fun j hj => hindex j (hj.trans hwi)) U T hT (by rw [hbi, ha])

end RealReductiveGroup
end Langlands.RealReductive
