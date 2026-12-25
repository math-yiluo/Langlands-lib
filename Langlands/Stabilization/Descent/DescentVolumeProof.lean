import Langlands.Stabilization.Descent.DescentVolume
import Langlands.Endoscopy.Weighted.WeightProjectionProof
import Langlands.LinearAlgebra.GMFamilyAffineBases

/-! # The determinant calculation for the real descent map -/

noncomputable section

namespace Langlands.Stabilization.Descent

open GMFamily Module Submodule

namespace Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G A M R L : Submodule ℝ E}

/-- Both diagonal factors are nonzero by the same rank calculation. -/
theorem factor_ne_zero (hi : A ⊓ L = G) (hs : A ⊔ L = M) :
    dDescent A G M L ≠ 0 := by
  have hga : G ≤ A := hi ▸ inf_le_left
  have hgl : G ≤ L := hi ▸ inf_le_right
  have ham : A ≤ M := hs ▸ le_sup_left
  have hlm : L ≤ M := hs ▸ le_sup_right
  have hinj := Endoscopy.Weighted.WeightProjection.descentProjection_injective hga hgl hs
  have hdim : finrank ℝ (M ⊓ Lᗮ : Submodule ℝ E) = finrank ℝ (A ⊓ Gᗮ : Submodule ℝ E) := by
    have h₁ := finrank_add_inf_finrank_orthogonal hlm
    have h₂ := finrank_add_inf_finrank_orthogonal hga
    have h₃ := finrank_sup_add_finrank_inf_eq A L
    rw [hs, hi] at h₃
    rw [inf_comm] at h₁ h₂
    omega
  exact (dDescent_ne_zero_iff hga ham hgl).mpr
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

private theorem project_twice (hr : R ≤ M) (x : E) :
    (M ⊓ Rᗮ : Submodule ℝ E)ᗮ.starProjection (M.starProjection x) = R.starProjection x := by
  have hy := R.starProjection_apply_mem x
  have ho : M.starProjection x - R.starProjection x ∈ Rᗮ := by
    have e : R.starProjection (M.starProjection x) = R.starProjection x :=
      congrArg Subtype.val (orthogonalProjectionOnto_starProjection_of_le hr x)
    rw [← e]
    exact R.sub_starProjection_mem_orthogonal _
  apply eq_starProjection_of_mem_orthogonal
  · exact (orthogonal_le (inf_le_right : M ⊓ Rᗮ ≤ Rᗮ)) (by simp)
  · rw [orthogonal_orthogonal]
    exact ⟨M.sub_mem (M.starProjection_apply_mem x) (hr hy), ho⟩

private theorem project_mem (hr : R ≤ M) {x : E} (hx : x ∈ Rᗮ) :
    M.starProjection x ∈ M ⊓ Rᗮ := by
  refine ⟨M.starProjection_apply_mem x, ?_⟩
  simpa using Rᗮ.sub_mem hx (orthogonal_le hr (M.sub_starProjection_mem_orthogonal x))

private theorem dimensions (hr : R ≤ M) (hs : R ⊔ L = ⊤) :
    finrank ℝ (M ⊓ Rᗮ : Submodule ℝ E) + finrank ℝ Lᗮ =
      finrank ℝ (M ⊓ (R ⊓ L : Submodule ℝ E)ᗮ : Submodule ℝ E) := by
  have h₁ := finrank_add_inf_finrank_orthogonal hr
  have h₂ := finrank_add_inf_finrank_orthogonal (le_trans (inf_le_left : R ⊓ L ≤ R) hr)
  have h₃ := finrank_sup_add_finrank_inf_eq R L
  have h₄ := finrank_add_finrank_orthogonal L
  rw [hs, finrank_top] at h₃
  rw [inf_comm _ M] at h₁ h₂
  omega

private theorem volume_local (hs : R ⊔ L = ⊤) :
    dDescent R (R ⊓ L) ⊤ L = gramVolume (fun k =>
      R.starProjection (stdOrthonormalBasis ℝ (Lᗮ : Submodule ℝ E) k : E)) := by
  have h := dimensions (le_top : R ≤ ⊤) hs
  have ht (V : Submodule ℝ E) : ⊤ ⊓ V = V := inf_eq_right.mpr le_top
  rw [ht, ht] at h
  unfold dDescent measureFactor
  rw [ht, ht, ht, ite_eq_left h, gramVolume_join_orthogonalProjection]
  simp only [starProjection_orthogonal_val, sub_sub_cancel]

end Volume

open Volume

/-- The transpose of the triangular map contributes just the combined local
factor, and the last projection scales its volume by the diagonal factor. -/
theorem descentVolume : DescentVolumeStatement := by
  intro E _ _ _ G A M R L ha hr hi hs ht
  let Z := R ⊓ L
  have hz : Z ≤ M := le_trans inf_le_left hr
  have hga : G ≤ A := hi ▸ inf_le_left
  have hgz : G ≤ Z := hi ▸ inf_le_right
  have hd := factor_ne_zero hi hs
  have hloc : dDescent R Z ⊤ L ≠ 0 := factor_ne_zero rfl ht
  let B := M ⊓ Rᗮ
  let C := Lᗮ
  let U := M ⊓ Zᗮ
  let b := stdOrthonormalBasis ℝ B
  let c := stdOrthonormalBasis ℝ C
  let I := Fin (finrank ℝ B) ⊕ Fin (finrank ℝ C)
  let v : I → E := Sum.elim (fun i => (b i : E)) fun j => (c j : E)
  have hv (i : I) : v i ∈ Zᗮ := by
    cases i with
    | inl j => exact orthogonal_le (inf_le_left : Z ≤ R) (b j).property.2
    | inr k => exact orthogonal_le (inf_le_right : Z ≤ L) (c k).property
  let w : I → U := fun i => ⟨M.starProjection (v i), project_mem hz (hv i)⟩
  have hw : gramVolume (fun i => (w i : E)) = dDescent R Z ⊤ L := by
    have hw' : (fun i => (w i : E)) = Sum.elim (fun j => (b j : E))
        (fun k => M.starProjection (c k : E)) := by
      funext i
      cases i with
      | inl j => exact starProjection_eq_self_iff.mpr (b j).property.1
      | inr k => rfl
    rw [hw', gramVolume_join_orthogonalProjection, volume_local ht]
    exact congrArg gramVolume (funext fun k => project_twice hr (c k : E))
  have hwli : LinearIndependent ℝ w := by
    apply (gramVolume_ne_zero_iff w).mp
    change gramVolume (fun i => (w i : E)) ≠ 0
    rwa [hw]
  have hcard : Fintype.card I = finrank ℝ U := by
    simp only [I, Fintype.card_sum, Fintype.card_fin]
    exact dimensions hr ht
  have heq := dDescent_mul_gramVolume hga ha hgz hd
    (basisOfLinearIndependentOfCardEqFinrank' w hwli hcard)
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank', hw] at heq
  have he (i : I) : descentProjection A G M Z (w i) =
      (A ⊓ Gᗮ : Submodule ℝ E).orthogonalProjectionOnto (v i) :=
    orthogonalProjectionOnto_starProjection_of_le (le_trans inf_le_left ha) (v i)
  simp only [he] at heq
  exact ⟨heq.symm, heq.symm.trans_ne (mul_ne_zero hd hloc)⟩

end Langlands.Stabilization.Descent
