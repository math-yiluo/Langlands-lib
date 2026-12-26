import Langlands.Stabilization.Descent.DescentProduct
import Langlands.LinearAlgebra.GMFamilyRootRestriction
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Separating the local real determinants -/

noncomputable section

namespace Langlands.Stabilization.Descent

open GMFamily GMFamily.RootRestriction Module Submodule
open scoped RealInnerProductSpace

namespace Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {P R L : ι → Submodule ℝ E}

omit [Fintype ι] in
private theorem project_mem (ho : Pairwise fun i j => P i ⟂ P j) (hr : ∀ i, R i ≤ P i)
    (i : ι) {x : E} (hx : x ∈ iSup R) : (P i).starProjection x ∈ R i := by
  refine Submodule.iSup_induction R hx (motive := fun y => (P i).starProjection y ∈ R i)
    (fun j y hy => ?_) (by simp) (fun u v hu hv => by rw [map_add]; exact add_mem hu hv)
  by_cases e : j = i
  · subst j
    rwa [starProjection_eq_self_iff.mpr (hr i hy)]
  · rw [(starProjection_apply_eq_zero_iff (P i)).mpr ((ho e).le (hr j hy))]
    exact zero_mem _

private theorem intersection (ho : Pairwise fun i j => P i ⟂ P j) (hp : iSup P = ⊤)
    (hr : ∀ i, R i ≤ P i) (hl : ∀ i, L i ≤ P i) :
    iSup R ⊓ iSup L = ⨆ i, R i ⊓ L i := by
  refine le_antisymm ?_ (iSup_le fun i => inf_le_inf (le_iSup R i) (le_iSup L i))
  intro x hx
  have e := (orthogonalFamily_iff_pairwise.mpr ho).sum_projection_of_mem_iSup x
    (by rw [hp]; exact mem_top)
  rw [← e]
  exact sum_mem fun i _ => (le_iSup (fun j => R j ⊓ L j) i)
    ⟨project_mem ho hr i hx.1, project_mem ho hl i hx.2⟩

omit [Fintype ι] in
private theorem spanning (ho : Pairwise fun i j => P i ⟂ P j) (hp : iSup P = ⊤)
    (hr : ∀ i, R i ≤ P i) (hl : ∀ i, L i ≤ P i) :
    iSup R ⊔ iSup L = ⊤ ↔ ∀ i, R i ⊔ L i = P i := by
  rw [← iSup_sup_eq]
  have hrl (i : ι) : R i ⊔ L i ≤ P i := sup_le (hr i) (hl i)
  constructor
  · intro h i
    refine le_antisymm (hrl i) ?_
    intro x hx
    have e := project_mem ho (R := fun j => R j ⊔ L j) hrl i (x := x)
      (by rw [h]; exact mem_top)
    rwa [starProjection_eq_self_iff.mpr hx] at e
  · intro h
    exact (congrArg iSup (funext h)).trans hp

private abbrev slice (P R : ι → Submodule ℝ E) (i : ι) := P i ⊓ (R i)ᗮ
private abbrev label (P R : ι → Submodule ℝ E) (i : ι) := Fin (finrank ℝ (slice P R i))
private def col (P R : ι → Submodule ℝ E) (i : ι) (j : label P R i) : E :=
  stdOrthonormalBasis ℝ (slice P R i) j

omit [Fintype ι] in
private theorem column_mem (P R : ι → Submodule ℝ E) (i : ι) (j : label P R i) :
    col P R i j ∈ slice P R i := (stdOrthonormalBasis ℝ (slice P R i) j).property

/-- Assemble the bases of the relative orthogonal complements, with separate
labels even when some summands have dimension zero. -/
private theorem collected (ho : Pairwise fun i j => P i ⟂ P j) (hp : iSup P = ⊤)
    (hr : ∀ i, R i ≤ P i) :
    ∃ b : OrthonormalBasis (Σ i, label P R i) ℝ (⊤ ⊓ (iSup R)ᗮ : Submodule ℝ E),
      ∀ a, (b a : E) = col P R a.1 a.2 := by
  let S : Submodule ℝ E := ⊤ ⊓ (iSup R)ᗮ
  let v := fun a : Σ i, label P R i => col P R a.1 a.2
  have hsub (a) : v a ∈ S := by
    refine ⟨mem_top, ?_⟩
    rw [← iInf_orthogonal]
    apply (Submodule.mem_iInf _).mpr
    intro j
    by_cases h : a.1 = j
    · subst j
      exact (column_mem P R _ _).2
    · exact orthogonal_le (hr j) ((ho h).le (column_mem P R a.1 a.2).1)
  have hf : OrthogonalFamily ℝ (fun i => slice P R i) (fun i => (slice P R i).subtypeₗᵢ) :=
    orthogonalFamily_iff_pairwise.mpr fun _ _ hij => (ho hij).mono inf_le_left inf_le_left
  have hv : Orthonormal ℝ v := hf.orthonormal_sigma_orthonormal
    (v_family := fun i => ⇑(stdOrthonormalBasis ℝ (slice P R i)))
    (fun i => (stdOrthonormalBasis ℝ (slice P R i)).orthonormal)
  let w : (Σ i, label P R i) → S := fun a => ⟨v a, hsub a⟩
  have hw : Orthonormal ℝ w := hv.codRestrict S hsub
  have hsp : (span ℝ (Set.range w))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    change (x : E) = 0
    have he := (orthogonalFamily_iff_pairwise.mpr ho).sum_projection_of_mem_iSup (x : E)
      (by rw [hp]; exact mem_top)
    refine he.symm.trans (Finset.sum_eq_zero fun i _ => ?_)
    have hxi : (x : E) ∈ (R i)ᗮ := orthogonal_le (le_iSup R i) x.property.2
    have hpi : (P i).starProjection (x : E) ∈ slice P R i := by
      refine ⟨(P i).starProjection_apply_mem _, ?_⟩
      simpa using (R i)ᗮ.sub_mem hxi
        (orthogonal_le (hr i) ((P i).sub_starProjection_mem_orthogonal (x : E)))
    let y : slice P R i := ⟨_, hpi⟩
    let b := stdOrthonormalBasis ℝ (slice P R i)
    have hy : y = 0 := by
      refine b.repr.injective ?_
      ext j
      rw [map_zero, OrthonormalBasis.repr_apply_apply]
      have hz : ⟪col P R i j, (x : E)⟫ = 0 := hx (w ⟨i,j⟩) (subset_span (Set.mem_range_self _))
      change ⟪col P R i j, (P i).starProjection (x : E)⟫ = 0
      rw [← inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.mpr (column_mem P R i j).1, hz]
    exact congrArg Subtype.val hy
  refine ⟨OrthonormalBasis.mkOfOrthogonalEqBot hw hsp, fun a => ?_⟩
  rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]

omit [FiniteDimensional ℝ E] in
/-- The place index gives the block decomposition of the Gram matrix. -/
private theorem gram_sigma {α : ι → Type*} [∀ i, Fintype (α i)]
    (ho : Pairwise fun i j => P i ⟂ P j) (v : ∀ i, α i → E) (hv : ∀ i j, v i j ∈ P i) :
    gramVolume (fun a : Sigma α => v a.1 a.2) = ∏ i, gramVolume (v i) := by
  classical
  obtain ⟨ord, _⟩ := exists_wellFoundedLT ι
  let _ : DecidableEq (Sigma α) := Classical.typeDecidableEq _
  let A := Matrix.gram ℝ (fun a : Sigma α => v a.1 a.2)
  have hb : A.BlockTriangular Sigma.fst := by
    intro a b h
    exact (ho (ne_of_gt h)).inner_eq (hv a.1 a.2) (hv b.1 b.2)
  have hk (i : ι) : (A.toSquareBlock Sigma.fst i).det = (Matrix.gram ℝ (v i)).det := by
    let f : α i → {a : Sigma α // a.1 = i} := fun j => ⟨⟨i,j⟩, rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        simpa [f] using h
      · rintro ⟨⟨j,x⟩, h⟩
        change j = i at h
        subst j
        exact ⟨x, rfl⟩
    exact (Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf) _).symm
  have hd : A.det = ∏ i, (Matrix.gram ℝ (v i)).det :=
    hb.det_fintype.trans (Finset.prod_congr rfl fun i _ => hk i)
  change Real.sqrt A.det = _
  rw [hd, Real.sqrt_prod _ (fun i _ => (Matrix.posSemidef_gram ℝ (v i)).det_nonneg)]
  rfl

private theorem dimension {X Y Z : Submodule ℝ E} (hx : X ≤ Z) (hy : Y ≤ Z) :
    finrank ℝ (Z ⊓ Xᗮ : Submodule ℝ E) + finrank ℝ (Z ⊓ Yᗮ : Submodule ℝ E) =
      finrank ℝ (Z ⊓ (X ⊓ Y : Submodule ℝ E)ᗮ : Submodule ℝ E) ↔ X ⊔ Y = Z := by
  have h₁ := finrank_add_inf_finrank_orthogonal hx
  have h₂ := finrank_add_inf_finrank_orthogonal hy
  have h₃ := finrank_add_inf_finrank_orthogonal (le_trans (inf_le_left : X ⊓ Y ≤ X) hx)
  have h₄ := finrank_sup_add_finrank_inf_eq X Y
  rw [inf_comm _ Z] at h₁ h₂ h₃
  constructor
  · exact fun _ => Submodule.eq_of_le_of_finrank_eq (sup_le hx hy) (by omega)
  · intro h
    rw [h] at h₄
    omega

private theorem factor {X Y Z : Submodule ℝ E} (hx : X ≤ Z) (hy : Y ≤ Z) (hs : X ⊔ Y = Z)
    {α β : Type*} [Fintype α] [Fintype β] (b : OrthonormalBasis α ℝ (Z ⊓ Xᗮ : Submodule ℝ E))
    (c : OrthonormalBasis β ℝ (Z ⊓ Yᗮ : Submodule ℝ E)) :
    dDescent X (X ⊓ Y) Z Y = gramVolume (Sum.elim (fun i => (b i : E)) fun j => (c j : E)) := by
  unfold dDescent measureFactor
  rw [ite_eq_left ((dimension hx hy).mpr hs), gramVolume_join_indep _ _ b,
    gramVolume_sum_swap, gramVolume_join_indep _ _ c, gramVolume_sum_swap]

private theorem vanish {X Y Z : Submodule ℝ E} (hx : X ≤ Z) (hy : Y ≤ Z) (hs : X ⊔ Y ≠ Z) :
    dDescent X (X ⊓ Y) Z Y = 0 := by
  unfold dDescent measureFactor
  exact ite_eq_right (mt (dimension hx hy).mp hs)

private theorem product_of_span (ho : Pairwise fun i j => P i ⟂ P j) (hp : iSup P = ⊤)
    (hr : ∀ i, R i ≤ P i) (hl : ∀ i, L i ≤ P i) (hs : iSup R ⊔ iSup L = ⊤) :
    dDescent (iSup R) (iSup R ⊓ iSup L) ⊤ (iSup L) =
      ∏ i, dDescent (R i) (R i ⊓ L i) (P i) (L i) := by
  have h := (spanning ho hp hr hl).mp hs
  obtain ⟨b, hb⟩ := collected ho hp hr
  obtain ⟨c, hc⟩ := collected ho hp hl
  let v := fun i => Sum.elim (col P R i) (col P L i)
  have hv (i j) : v i j ∈ P i := by
    cases j with
    | inl j => exact (column_mem P R i j).1
    | inr j => exact (column_mem P L i j).1
  rw [factor le_top le_top hs b c, ← gramVolume_reindex
    (Equiv.sigmaSumDistrib (label P R) (label P L))]
  refine Eq.trans ?_ ((gram_sigma ho v hv).trans ?_)
  · apply congrArg gramVolume
    funext ⟨i, j⟩
    cases j with
    | inl j => exact hb ⟨i,j⟩
    | inr j => exact hc ⟨i,j⟩
  · exact Finset.prod_congr rfl fun i _ => (factor (hr i) (hl i) (h i)
      (stdOrthonormalBasis ℝ (slice P R i)) (stdOrthonormalBasis ℝ (slice P L i))).symm

end Product

/-- Intersection, spanning and the product of the local descent factors. -/
theorem descentProduct : DescentProductStatement := by
  classical
  intro E _ _ _ ι _ P R L ho hp hr hl
  have h := Product.spanning ho hp hr hl
  refine ⟨Product.intersection ho hp hr hl, h, ?_⟩
  by_cases hs : iSup R ⊔ iSup L = ⊤
  · exact Product.product_of_span ho hp hr hl hs
  obtain ⟨i, hi⟩ := not_forall.mp (mt h.mpr hs)
  rw [Product.vanish le_top le_top hs,
    Finset.prod_eq_zero (Finset.mem_univ i) (Product.vanish (hr i) (hl i) hi)]

end Langlands.Stabilization.Descent
