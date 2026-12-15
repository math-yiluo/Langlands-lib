import Langlands.Representation.RealReductive.SplitFrameJacobianStatement

open Module Langlands.LinearAlgebra.WeightedBasis Matrix
set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive

universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {ι : Type w} [Fintype ι] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]

namespace SplitFrame

private theorem isolated (M : Matrix (β ⊕ γ) (β ⊕ γ) K)
    (h : ∀ k : γ, (∀ j, j ≠ .inr k → M (.inr k) j = 0) ∨
      (∀ j, j ≠ .inr k → M j (.inr k) = 0)) :
    M.det = M.toBlocks₁₁.det * ∏ k, M (.inr k) (.inr k) := by
  let D := diagonal fun k => M (.inr k) (.inr k)
  let N := fromBlocks M.toBlocks₁₁ 0 0 D
  suffices M.det = N.det by rw [this]; simp [N, D]
  rw [det_apply, det_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg (Equiv.Perm.sign σ • ·) ?_
  by_cases hf : ∀ k, σ (.inr k) = .inr k
  · apply Finset.prod_congr rfl
    rintro (j | k) _
    · cases he : σ (.inl j) with
      | inl l => rfl
      | inr l => exact False.elim (Sum.inl_ne_inr (σ.injective (he.trans (hf l).symm)))
    · simp [hf, N, D]
  push Not at hf
  obtain ⟨k,hk⟩ := hf
  have hn : N (σ (.inr k)) (.inr k) = 0 := by
    cases he : σ (.inr k) with
    | inl j => rfl
    | inr j =>
      have ne : j ≠ k := fun heq => hk (he.trans (congrArg Sum.inr heq))
      simp [N, D, ne]
  rw [Finset.prod_eq_zero (f := fun j => N (σ j) j) (Finset.mem_univ (.inr k)) hn]
  rcases h k with hr | hc
  · obtain ⟨j,hj⟩ := σ.surjective (.inr k)
    have hjk : j ≠ .inr k := by rintro rfl; contradiction
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [hj, hr _ hjk]
  · exact Finset.prod_eq_zero (Finset.mem_univ (.inr k)) (hc _ hk)

private theorem splitBasis (b : Basis ι K V) (w : ι → ℝ)
    (a : α ≃ {i // w i < 0}) (p : β ≃ {i // 0 < w i})
    (H : Submodule K V) (hH : H = supp b (fun i => w i = 0)) (c : Basis γ K H) :
    ∃ C : Basis (α ⊕ β ⊕ γ) K V,
      (∀ i, C (.inl i) = b (a i).val) ∧
      (∀ j, C (.inr (.inl j)) = b (p j).val) ∧
      (∀ k, C (.inr (.inr k)) = c k) ∧
      ∀ i x, C.repr x (.inl i) = b.repr x (a i).val := by
  classical
  subst H
  let H := supp b (fun i => w i = 0)
  let P : V →ₗ[K] H := (proj b (fun i => w i = 0)).codRestrict H (proj_mem_supp b _)
  let X : α ⊕ β ⊕ γ → V := Sum.elim (fun i => b (a i).val)
    (Sum.elim (fun j => b (p j).val) (fun k => c k))
  let Y : α ⊕ β ⊕ γ → Dual K V := Sum.elim (fun i => b.coord (a i).val)
    (Sum.elim (fun j => b.coord (p j).val) (fun k => (c.coord k).comp P))
  have hap (i j) : (a i).val ≠ (p j).val := by
    intro he
    exact (not_lt_of_ge (p j).property.le) (he ▸ (a i).property)
  have dual (i j) : Y i (X j) = if j = i then 1 else 0 := by
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    · simp [Y,X,Finsupp.single_apply, Subtype.val_inj]
    · simp [Y,X,(hap i j).symm]
    · exact ((c j).property (a i).val (a i).property.ne).trans (by simp)
    · simp [Y,X,hap j i]
    · simp [Y,X,Finsupp.single_apply, Subtype.val_inj]
    · exact ((c j).property (p i).val (p i).property.ne').trans (by simp)
    · have hp : P (b (a j).val) = 0 := Subtype.ext (by
        simp [P, proj_basis, (a j).property.ne])
      simp [Y,X,hp]
    · have hp : P (b (p j).val) = 0 := Subtype.ext (by
        simp [P, proj_basis, (p j).property.ne'])
      simp [Y,X,hp]
    · have hp : P (c j) = c j := Subtype.ext (proj_eq_self b (c j).property)
      simp [Y,X,hp,Finsupp.single_apply]
  have li : LinearIndependent K X := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have hi := congrArg (Y i) hg
    simpa only [map_sum, map_smul, dual, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero] using hi
  have sp : ⊤ ≤ Submodule.span K (Set.range X) := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases lt_trichotomy (w i) 0 with hi | hi | hi
    · obtain ⟨j,hj⟩ := a.surjective ⟨i,hi⟩
      exact Submodule.subset_span ⟨.inl j, by simp [X,hj]⟩
    · let y : H := ⟨b i,basis_mem_supp b hi⟩
      have he := congrArg H.subtype (c.sum_repr y)
      rw [map_sum] at he
      change H.subtype y ∈ Submodule.span K (Set.range X)
      rw [← he]
      apply Submodule.sum_mem
      intro k _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (.inr k),rfl⟩)
    · obtain ⟨j,hj⟩ := p.surjective ⟨i,hi⟩
      exact Submodule.subset_span ⟨.inr (.inl j), by simp [X,hj]⟩
  let C := Basis.mk li sp
  have he (j) : C j = X j := Basis.mk_apply li sp j
  refine ⟨C,fun i => he _,fun j => he _,fun k => he _,fun i x => ?_⟩
  have hc : C.coord (.inl i) = Y (.inl i) := by
    apply C.ext
    intro j
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, he, dual]
  exact LinearMap.congr_fun hc x

end SplitFrame

/-- Factor the Jacobian using the negative principal minor and the isolated
rows or columns at zero weight. -/
theorem splitFrameJacobian (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (ι : Type w) [Fintype ι] : SplitFrameJacobianStatement K V ι := by
  intro α β γ _ _ _ _ _ _ b w a p H hH c
  obtain ⟨C,ha,hp,hc,hr⟩ := SplitFrame.splitBasis b w a p H hH c
  refine ⟨C,ha,hp,hc,?_⟩
  intro J M hM hiso
  let P := proj b (fun l => w l < 0)
  have hn (i) : P (C (.inl i)) = C (.inl i) := by
    rw [ha,proj_basis,ite_eq_left (a i).property]
  have hz (j) : P (C (.inr j)) = 0 := by
    cases j with
    | inl j => rw [hp,proj_basis,ite_eq_right (not_lt_of_ge (p j).property.le)]
    | inr j =>
      rw [hc]
      have hm := (le_of_eq hH) (c j).property
      exact proj_eq_zero b (fun i hi => not_lt_of_ge (le_of_eq hi.symm)) hm
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    change M (.inl i) (.inr j) = 0
    rw [hM,hz,map_zero,map_zero,Finsupp.zero_apply]
  let T := 1 + (J - 1) * P
  let N := LinearMap.toMatrix C C T
  have h1 (j) : T (C (.inl j)) = J (C (.inl j)) := by
    simp [T,Module.End.mul_apply,hn]
  have h2 (j) : T (C (.inr j)) = C (.inr j) := by
    simp [T,Module.End.mul_apply,hz]
  have hN : fromBlocks M.toBlocks₁₁ 0 N.toBlocks₂₁ 1 = N := by
    ext (i | i) (j | j)
    · change M (.inl i) (.inl j) = LinearMap.toMatrix C C T (.inl i) (.inl j)
      rw [LinearMap.toMatrix_apply, h1, hr, hM, hn]
    · simp [N,LinearMap.toMatrix_apply,h2]
    · rfl
    · simp [N,LinearMap.toMatrix_apply,h2,Matrix.one_apply,Finsupp.single_apply,eq_comm]
  have hd : coordinateMinor b (fun l => w l < 0) J = M.toBlocks₁₁.det := by
    change LinearMap.det T = _
    rw [← LinearMap.det_toMatrix C]
    change N.det = _
    rw [← hN,det_fromBlocks_zero₁₂,det_one,mul_one]
  have hdet : M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
    calc
      M.det = (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).det :=
        congrArg Matrix.det (fromBlocks_toBlocks M).symm
      _ = _ := by rw [h12,det_fromBlocks_zero₁₂]
  rw [hdet,hd,SplitFrame.isolated M.toBlocks₂₂ hiso,mul_assoc]
  rfl

end Langlands.RealReductive
