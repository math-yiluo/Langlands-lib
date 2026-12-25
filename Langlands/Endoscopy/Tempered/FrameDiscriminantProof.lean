import Langlands.Endoscopy.Tempered.FrameDiscriminantStatement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # The determinant identity for a centralizer and an orbit pairing -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Module LinearMap
open LinearMap (BilinForm)

namespace FrameDiscriminant

variable {F Y I J : Type*} [Field F] [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

private theorem extendMap (d : Y →ₗ[F] Y) (c : I → Y) (p : J → Y)
    (b : Basis (I ⊕ J) F Y) (hb : ⇑b = Sum.elim c p) (hk : Submodule.span F (Set.range c) = ker d) :
    ∃ D : Y →ₗ[F] Y, (∀ z ∈ ker d, D z = z) ∧ (∀ j, D (p j) = d (p j)) ∧
      LinearMap.det D = frameDiscriminant d := by
  let D := b.constr F (Sum.elim c (d ∘ p))
  have hc (i : I) : D (c i) = c i := by
    simpa only [hb, Sum.elim_inl] using b.constr_basis F (Sum.elim c (d ∘ p)) (.inl i)
  have hp (j : J) : D (p j) = d (p j) := by
    simpa only [hb, Sum.elim_inr, Function.comp_apply] using
      b.constr_basis F (Sum.elim c (d ∘ p)) (.inr j)
  have hsub : ker d ≤ ker (D - LinearMap.id) := by
    rw [← hk, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_ker.mpr (sub_eq_zero.mpr (hc i))
  have hfix (z : Y) (hz : z ∈ ker d) : D z = z := sub_eq_zero.mp (mem_ker.mp (hsub hz))
  refine ⟨D, hfix, hp, ?_⟩
  have hD : ker d ≤ (ker d).comap D := by
    intro z hz
    change D z ∈ ker d
    rwa [hfix z hz]
  have hres : D.restrict hD = LinearMap.id := by
    ext z
    exact hfix z z.property
  have hq : (ker d).mkQ.comp D = (ker d).mkQ.comp d := by
    apply b.ext
    rintro (i | j)
    · have hz : c i ∈ ker d := hk ▸ Submodule.subset_span (Set.mem_range_self i)
      rw [hb, Sum.elim_inl, LinearMap.comp_apply, LinearMap.comp_apply, hc, mem_ker.mp hz,
        map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hz
    · rw [hb, Sum.elim_inr, LinearMap.comp_apply, LinearMap.comp_apply, hp]
  rw [det_eq_det_mul_det (ker d) D hD, hres, LinearMap.det_id, one_mul, frameDiscriminant]
  congr 1
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on (ker d) z (fun y => ?_)
  exact LinearMap.congr_fun hq y

end FrameDiscriminant

theorem frameDiscriminant_identity : FrameDiscriminantStatement := by
  intro F _ Y _ _ _ I _ _ J _ _ β d c p hβ hskew hk hb M
  obtain ⟨b, hb⟩ := hb
  obtain ⟨D, hfix, hp, hdet⟩ := FrameDiscriminant.extendMap d c p b hb hk
  have hdc (i : I) : c i ∈ ker d := by
    rw [← hk]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hc (i : I) : D (c i) = c i := hfix _ (hdc i)
  have hzero (i : I) (z : Y) : β (c i) (d z) = 0 := by
    rw [hskew, mem_ker.mp (hdc i), map_zero, LinearMap.zero_apply, neg_zero]
  have hfull : framePairing β M M = (BilinForm.toMatrix b β).det := by
    unfold framePairing
    congr 1
    ext i j
    rw [BilinForm.toMatrix_apply, hb]
    rfl
  refine ⟨hfull ▸ (BilinForm.nondegenerate_iff_det_ne_zero b).mp hβ, ?_, ?_⟩
  · intro h
    obtain ⟨v, hv, hnull⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let y := ∑ j, v j • p j
    have he : β.flip (d y) = 0 := by
      apply b.ext
      rintro (i | j)
      · rw [hb, Sum.elim_inl]
        exact hzero i y
      · rw [hb, Sum.elim_inr]
        change β (p j) (d y) = 0
        simpa [y, map_sum, Matrix.mulVec, dotProduct, mul_comm] using congrFun hnull j
    have hy : y ∈ ker d := mem_ker.mpr (hβ.2 _ (fun z => LinearMap.congr_fun he z))
    have hy' : y = 0 := by
      rw [← hfix y hy, ← mem_ker.mp hy]
      simp [y, map_sum, hp]
    have hli : LinearIndependent F p := by
      simpa [hb, Function.comp_def] using b.linearIndependent.comp Sum.inr Sum.inr_injective
    exact hv (funext (Fintype.linearIndependent_iff.mp hli v hy'))
  · have hmat : BilinForm.toMatrix b (β.compRight D) =
        Matrix.fromBlocks (Matrix.of fun i j => β (c i) (c j)) 0
          (Matrix.of fun i j => β (p i) (c j)) (Matrix.of fun i j => β (p i) (d (p j))) := by
      ext (i | i) (j | j) <;> rw [BilinForm.toMatrix_apply, hb]
      · exact congrArg (β (c i)) (hc j)
      · exact (congrArg (β (c i)) (hp j)).trans (hzero i _)
      · exact congrArg (β (p i)) (hc j)
      · exact congrArg (β (p i)) (hp j)
    have h := congrArg Matrix.det hmat
    rw [BilinForm.toMatrix_compRight, Matrix.det_mul, LinearMap.det_toMatrix,
      Matrix.det_fromBlocks_zero₁₂, hdet, ← hfull] at h
    exact h

end Langlands.Endoscopy.Tempered
