import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.IwasawaPositiveRootBasis
import Langlands.Representation.RealReductive.IwasawaProjectionDerivative

/-! # The trace formula for the Iwasawa log derivative -/

noncomputable section

open Set
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates)

@[instance_reducible]
private def lieTraceCore (R : RealReductiveGroup A G) : InnerProductSpace.Core ℝ R.lieAlgebra :=
  let c := traceInnerProductCore R.dagger R.dagger_isPositive
  letI := c.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore
    (show PreInnerProductSpace.Core ℝ A from inferInstance)
  (inferInstance : InnerProductSpace ℝ R.lieAlgebra.toSubmodule).toCore

local instance (R : RealReductiveGroup A G) : NormedAddCommGroup R.lieAlgebra :=
  (lieTraceCore R).toNormedAddCommGroup

local instance (R : RealReductiveGroup A G) : InnerProductSpace ℝ R.lieAlgebra :=
  InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from
    letI := lieTraceCore R
    inferInstance)

local notation "𝔤" => R.lieAlgebra
local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
local notation "ad" => LieAlgebra.ad ℝ R.lieAlgebra

private theorem inner_bracket (X Y Z : 𝔤) :
    ⟪⁅X, Y⁆, Z⟫_ℝ = ⟪Y, ⁅R.daggerLie X, Z⁆⟫_ℝ := by
  change involutionTraceForm R.dagger ((X : A) * Y - (Y : A) * X) Z =
    involutionTraceForm R.dagger Y (R.dagger (X : A) * Z - (Z : A) * R.dagger X)
  simp only [map_sub, LinearMap.sub_apply]
  rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right]

private theorem ad_isSymmetric {X : 𝔤} (hX : R.daggerLie X = X) :
    (ad X).IsSymmetric := by
  intro Y Z
  rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, inner_bracket, hX]

private theorem dagger_split (X : d.split) : R.daggerLie (X : 𝔤) = X :=
  Subtype.ext (R.mem_pSpace.mp (d.isMaximalAbelian.prop.1 X.property))

private theorem trace_eq_sum_inner {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (e : OrthonormalBasis ι ℝ E) (T : Module.End ℝ E) :
    LinearMap.trace ℝ E T = ∑ i, ⟪e i, T (e i)⟫_ℝ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace _ e.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply]

private def positiveProjection : 𝔤 →ₗ[ℝ] 𝔫 :=
  (𝔫).projectionOnto _ (𝔫).isCompl_orthogonal

private def adCompression : 𝔤 →ₗ[ℝ] Module.End ℝ 𝔫 where
  toFun X := d.positiveProjection ∘ₗ ad X ∘ₗ (𝔫).subtype
  map_add' X Z := by
    apply LinearMap.ext
    intro Y
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
  map_smul' c X := by
    apply LinearMap.ext
    intro Y
    simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

private theorem inner_adCompression (X : 𝔤) (Y Z : 𝔫) :
    ⟪Y, d.adCompression X Z⟫_ℝ = ⟪(Y : 𝔤), ⁅X, (Z : 𝔤)⁆⟫_ℝ :=
  (𝔫).inner_orthogonalProjectionOnto_eq_of_mem_left _ _

private theorem adCompression_split_apply {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (X : d.split), ⁅(X : 𝔤), (b i : 𝔤)⁆ = α i X • (b i : 𝔤))
    (X : d.split) (Y : 𝔫) :
    (d.adCompression (X : 𝔤) Y : 𝔤) = ⁅(X : 𝔤), (Y : 𝔤)⁆ := by
  have hmem : ⁅(X : 𝔤), (Y : 𝔤)⁆ ∈ 𝔫 := by
    change (ad (X : 𝔤)) ((𝔫).subtype Y) ∈ 𝔫
    rw [← b.sum_repr Y, map_sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, map_smul, LieAlgebra.ad_apply, Submodule.subtype_apply, hroot]
    exact (𝔫).smul_mem _ ((𝔫).smul_mem _ (b i).property)
  change (𝔫).starProjection ⁅(X : 𝔤), (Y : 𝔤)⁆ = _
  exact (𝔫).starProjection_eq_self_iff.mpr hmem

private theorem trace_adCompression_split {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (X : d.split), ⁅(X : 𝔤), (b i : 𝔤)⁆ = α i X • (b i : 𝔤))
    (X : d.split) :
    LinearMap.trace ℝ 𝔫 (d.adCompression (X : 𝔤)) = 2 * d.rho X := by
  have hmem (Y : 𝔤) (hY : Y ∈ 𝔫) : ad (X : 𝔤) Y ∈ 𝔫 := by
    change ⁅(X : 𝔤), Y⁆ ∈ 𝔫
    rw [← d.adCompression_split_apply b α hroot X ⟨Y, hY⟩]
    exact (d.adCompression (X : 𝔤) ⟨Y, hY⟩).property
  change _ = 2 * ((2 : ℝ)⁻¹ * LinearMap.trace ℝ 𝔫 ((ad (X : 𝔤)).restrict hmem))
  rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  congr 1
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  exact d.adCompression_split_apply b α hroot X Y

private theorem two_mul_iwasawaLogDerivative_eq_trace {n : ℕ}
    (b : Module.Basis (Fin n) ℝ 𝔫) (α : Fin n → Module.Dual ℝ d.split)
    (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (X : d.split), ⁅(X : 𝔤), (b i : 𝔤)⁆ = α i X • (b i : 𝔤))
    (X : 𝔤) :
    2 * d.iwasawaLogDerivative X = LinearMap.trace ℝ 𝔫 (d.adCompression X) := by
  let T := d.adCompression (d.direction : 𝔤)
  have hT : T.IsSymmetric := by
    intro Y Z
    change ⟪d.adCompression (d.direction : 𝔤) Y, Z⟫_ℝ =
      ⟪Y, d.adCompression (d.direction : 𝔤) Z⟫_ℝ
    rw [real_inner_comm Z, d.inner_adCompression, real_inner_comm ⁅(d.direction : 𝔤), (Y : 𝔤)⁆,
      d.inner_adCompression]
    exact (ad_isSymmetric (d.dagger_split d.direction)) (Y : 𝔤) (Z : 𝔤)
  let e := hT.eigenvectorBasis rfl
  have he (i : Fin (Module.finrank ℝ 𝔫)) :
      ⁅(d.direction : 𝔤), (e i : 𝔤)⁆ = hT.eigenvalues rfl i • (e i : 𝔤) := by
    rw [← d.adCompression_split_apply b α hroot]
    exact congrArg Subtype.val (hT.apply_eigenvectorBasis rfl i)
  let τ := (LinearMap.trace ℝ 𝔫).comp d.adCompression
  have hb (j : Fin n) : τ (b j : 𝔤) = 0 := by
    have hdiag (i : Fin (Module.finrank ℝ 𝔫)) :
        ⟪(e i : 𝔤), ⁅(b j : 𝔤), (e i : 𝔤)⁆⟫_ℝ = 0 := by
      let D := (d.direction : 𝔤)
      let E := (e i : 𝔤)
      let F := (b j : 𝔤)
      have h := (ad_isSymmetric (d.dagger_split d.direction)) E ⁅F, E⁆
      change ⟪⁅D, E⁆, ⁅F, E⁆⟫_ℝ = ⟪E, ⁅D, ⁅F, E⁆⁆⟫_ℝ at h
      dsimp only [D, E, F] at h
      rw [leibniz_lie, he i, hroot j d.direction, smul_lie, lie_smul,
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right] at h
      exact (mul_eq_zero.mp (by linarith : α j d.direction * ⟪E, ⁅F, E⁆⟫_ℝ = 0)).resolve_left
        (hpos j).ne'
    change LinearMap.trace ℝ 𝔫 (d.adCompression (b j : 𝔤)) = 0
    rw [trace_eq_sum_inner e]
    simp_rw [d.inner_adCompression, hdiag, Finset.sum_const_zero]
  have hn (Y : 𝔫) : τ (Y : 𝔤) = 0 := by
    change (τ.comp (𝔫).subtype) Y = 0
    rw [← b.sum_repr Y, map_sum]
    simp [hb]
  have hk (Y : 𝔤) (hY : Y ∈ R.realKAlgebra) : τ Y = 0 := by
    have hy : R.daggerLie Y = -Y := Subtype.ext (R.mem_realKAlgebra.mp hY)
    change LinearMap.trace ℝ 𝔫 (d.adCompression Y) = 0
    rw [trace_eq_sum_inner e]
    apply Finset.sum_eq_zero
    intro i _
    rw [d.inner_adCompression]
    have h := inner_bracket (R := R) Y (e i : 𝔤) (e i : 𝔤)
    rw [hy, neg_lie, inner_neg_right, real_inner_comm (e i : 𝔤)] at h
    linarith
  have hc := R.isCompl_iwasawaSpace_realKAlgebra d.isMaximalAbelian d.direction d.isRegular
  have hmem : X ∈ (d.split.toSubmodule ⊔ 𝔫) ⊔ R.realKAlgebra.toSubmodule := by
    rw [hc.sup_eq_top]
    trivial
  obtain ⟨U, hU, Y, hY, rfl⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨B, hB, N, hN, rfl⟩ := Submodule.mem_sup.mp hU
  change 2 * d.iwasawaLogDerivative (B + N + Y) = τ (B + N + Y)
  rw [map_add, map_add, map_add, map_add, d.iwasawaLogDerivative_split ⟨B, hB⟩,
    d.iwasawaLogDerivative_nilpotent ⟨N, hN⟩, d.iwasawaLogDerivative_compact hY,
    hn ⟨N, hN⟩, hk _ hY, add_zero, add_zero, add_zero, add_zero]
  exact (d.trace_adCompression_split b α hroot ⟨B, hB⟩).symm

private theorem inner_eq_zero_of_eigenvalues_ne {T : Module.End ℝ 𝔤} (hT : T.IsSymmetric)
    {X Y : 𝔤} {s t : ℝ} (hX : T X = s • X) (hY : T Y = t • Y) (hst : s ≠ t) :
    ⟪X, Y⟫_ℝ = 0 := by
  have h := hT X Y
  rw [hX, hY, real_inner_smul_left, real_inner_smul_right] at h
  have hm : (s - t) * ⟪X, Y⟫_ℝ = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hst)

private theorem inner_eq_zero_on_basis {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (F : 𝔫 →ₗ[ℝ] 𝔤) (X : 𝔤) (h : ∀ i, ⟪X, F (b i)⟫_ℝ = 0) (Y : 𝔫) :
    ⟪X, F Y⟫_ℝ = 0 := by
  rw [← b.sum_repr Y, map_sum, inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, real_inner_smul_right, h, mul_zero]

private theorem ad_dagger_root {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (X : d.split), ⁅(X : 𝔤), (b i : 𝔤)⁆ = α i X • (b i : 𝔤))
    (X : d.split) (i : Fin n) :
    ad (X : 𝔤) (R.daggerLie (b i : 𝔤)) = -α i X • R.daggerLie (b i : 𝔤) := by
  have h := congrArg R.daggerLie (hroot i X)
  rw [R.daggerLie_lie, d.dagger_split X, map_smul] at h
  rw [LieAlgebra.ad_apply, ← lie_skew, h, neg_smul]

private theorem mem_nilpotent_of_ad_eigen_pos {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (X : d.split), ⁅(X : 𝔤), (b i : 𝔤)⁆ = α i X • (b i : 𝔤))
    {Z : d.split} (hZ : ∀ i, 0 ≤ α i Z) {X : 𝔤} {s : ℝ}
    (hX : ad (Z : 𝔤) X = s • X) (hs : 0 < s) : X ∈ 𝔫 := by
  let C := (ad (d.direction : 𝔤)).eigenspace 0
  let Q := C ⊔ (𝔫).map R.daggerLie
  have hD := ad_isSymmetric (d.dagger_split d.direction)
  have hT := ad_isSymmetric (d.dagger_split Z)
  have hC (Y : 𝔤) (hY : Y ∈ C) : ⁅(d.direction : 𝔤), Y⁆ = 0 := by
    simpa only [LieAlgebra.ad_apply, zero_smul] using Module.End.mem_eigenspace_iff.mp hY
  have hQ (V : 𝔤) (hzero : ∀ Y ∈ C, ⟪V, Y⟫_ℝ = 0)
      (hnegative : ∀ i, ⟪V, R.daggerLie (b i : 𝔤)⟫_ℝ = 0) : V ∈ Qᗮ := by
    rw [Submodule.mem_orthogonal']
    intro Y hY
    obtain ⟨Y₀, hY₀, Y₁, ⟨W, hW, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hY
    have hW' := d.inner_eq_zero_on_basis b (R.daggerLie.comp (𝔫).subtype) V hnegative ⟨W, hW⟩
    rw [inner_add_right, hzero _ hY₀, zero_add]
    exact hW'
  have hn : 𝔫 ≤ Qᗮ := by
    intro V hV
    apply hQ
    · intro Y hY
      rw [real_inner_comm Y]
      apply d.inner_eq_zero_on_basis b (𝔫).subtype Y _ ⟨V, hV⟩
      intro i
      have hY' : ad (d.direction : 𝔤) Y = (0 : ℝ) • Y := by
        simpa only [LieAlgebra.ad_apply, zero_smul] using hC Y hY
      exact inner_eq_zero_of_eigenvalues_ne hD hY' (hroot i d.direction) (hpos i).ne
    · intro i
      rw [real_inner_comm (R.daggerLie (b i : 𝔤))]
      apply d.inner_eq_zero_on_basis b (𝔫).subtype _ _ ⟨V, hV⟩
      intro j
      exact inner_eq_zero_of_eigenvalues_ne hD (d.ad_dagger_root b α hroot d.direction i)
        (hroot j d.direction) (by linarith [hpos i, hpos j])
  have hXQ : X ∈ Qᗮ := by
    apply hQ
    · intro Y hY
      have hY' : ad (Z : 𝔤) Y = (0 : ℝ) • Y := by
        rw [LieAlgebra.ad_apply, zero_smul]
        exact (d.isRegular Y).mp (hC Y hY) Z
      exact inner_eq_zero_of_eigenvalues_ne hT hX hY' hs.ne'
    · intro i
      exact inner_eq_zero_of_eigenvalues_ne hT hX (d.ad_dagger_root b α hroot Z i)
        (by linarith [hZ i])
  have htop : 𝔫 ⊔ Q = ⊤ := by
    rw [← sup_assoc]
    exact R.iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top
      (d.isMaximalAbelian.prop.1 d.direction.property)
  obtain ⟨V, hV, W, hW, heq⟩ := Submodule.mem_sup.mp (show X ∈ 𝔫 ⊔ Q by rw [htop]; trivial)
  have hW' : W ∈ Qᗮ := by
    have h := (Qᗮ).sub_mem hXQ (hn hV)
    rwa [← heq, add_sub_cancel_left] at h
  have hwzero := Submodule.disjoint_def.mp Q.orthogonal_disjoint W hW hW'
  rwa [← heq, hwzero, add_zero]

private theorem mem_orthogonal_nilpotent_of_ad_eigen_neg {n : ℕ}
    (b : Module.Basis (Fin n) ℝ 𝔫) (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (X : d.split), ⁅(X : 𝔤), (b i : 𝔤)⁆ = α i X • (b i : 𝔤))
    {Z : d.split} (hZ : ∀ i, 0 ≤ α i Z) {X : 𝔤} {s : ℝ}
    (hX : ad (Z : 𝔤) X = s • X) (hs : s < 0) : X ∈ (𝔫)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro Y hY
  apply d.inner_eq_zero_on_basis b (𝔫).subtype X _ ⟨Y, hY⟩
  intro i
  exact inner_eq_zero_of_eigenvalues_ne (ad_isSymmetric (d.dagger_split Z))
    hX (hroot i Z) (by linarith [hZ i])

private def compactAdjointIsometry (k : R.maximalCompact) : 𝔤 ≃ₗᵢ[ℝ] 𝔤 where
  toLinearEquiv := R.adjoint (k : G)
  norm_map' X := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    let u := R.toUnits (k : G)
    have hk : R.dagger (u : A) * (u : A) = 1 :=
      (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property
    have hu : R.dagger (u : A) = (↑u⁻¹ : A) := by
      rw [← mul_one (R.dagger (u : A)), ← u.mul_inv, ← mul_assoc, hk, one_mul]
    have hu' : R.dagger (↑u⁻¹ : A) = (u : A) := by rw [← hu, R.dagger.apply_apply]
    change involutionTraceForm R.dagger (R.adjoint (k : G) X : 𝔤)
      (R.adjoint (k : G) X : 𝔤) = involutionTraceForm R.dagger (X : A) X
    simp only [R.coe_adjoint_apply]
    change involutionTraceForm R.dagger ((u : A) * (X : A) * (↑u⁻¹ : A))
      ((u : A) * (X : A) * (↑u⁻¹ : A)) = _
    rw [mul_assoc, involutionTraceForm_mul_left, hu,
      ← mul_assoc (↑u⁻¹ : A) (u : A), u.inv_mul, one_mul,
      involutionTraceForm_mul_right, hu', mul_assoc, u.inv_mul, mul_one]

private theorem trace_adCompression_eq_sum_eigen {ι : Type*} [Fintype ι]
    (X : 𝔤) (e : OrthonormalBasis ι ℝ 𝔤) (eigenvalue : ι → ℝ)
    (he : ∀ i, ad X (e i) = eigenvalue i • e i) :
    LinearMap.trace ℝ 𝔫 (d.adCompression X) =
      ∑ i, eigenvalue i * ⟪e i, (𝔫).starProjection (e i)⟫_ℝ := by
  change LinearMap.trace ℝ 𝔫 (((𝔫).projectionOnto _ (𝔫).isCompl_orthogonal ∘ₗ ad X) ∘ₗ
    (𝔫).subtype) = _
  rw [LinearMap.trace_comp_comm', trace_eq_sum_inner e]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪e i, (𝔫).starProjection (ad X (e i))⟫_ℝ = _
  rw [he, map_smul, real_inner_smul_right]

private theorem inner_starProjection_bounds (X : 𝔤) (hX : ‖X‖ = 1) :
    0 ≤ ⟪X, (𝔫).starProjection X⟫_ℝ ∧ ⟪X, (𝔫).starProjection X⟫_ℝ ≤ 1 := by
  let x := (𝔫).starProjection X
  have hx : ⟪X, x⟫_ℝ = ⟪x, x⟫_ℝ := by
    have h := (𝔫).starProjection_inner_eq_zero X x ((𝔫).starProjection_apply_mem X)
    rwa [inner_sub_left, sub_eq_zero] at h
  have hn : ‖x‖ ≤ 1 := ((𝔫).norm_projection_orthogonal_le X).trans_eq hX
  rw [show (𝔫).starProjection X = x from rfl, hx, real_inner_self_eq_norm_sq]
  exact ⟨sq_nonneg _, (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hn |>.trans_eq (one_pow _)⟩

theorem iwasawaLogDerivative_adjoint_le_rho {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (X : d.split), ⁅(X : 𝔤), (b i : 𝔤)⁆ = α i X • (b i : 𝔤))
    (Z : d.split) (hZ : ∀ i, 0 ≤ α i Z) (k : R.maximalCompact) :
    d.iwasawaLogDerivative (R.adjoint (k : G) (Z : 𝔤)) ≤ d.rho Z := by
  let T := ad (Z : 𝔤)
  have hT : T.IsSymmetric := ad_isSymmetric (d.dagger_split Z)
  let e := hT.eigenvectorBasis rfl
  let eigenvalue := hT.eigenvalues rfl
  let e' := e.map (compactAdjointIsometry k)
  have he (i : Fin (Module.finrank ℝ 𝔤)) : ad (Z : 𝔤) (e i) = eigenvalue i • e i :=
    hT.apply_eigenvectorBasis rfl i
  have he' (i : Fin (Module.finrank ℝ 𝔤)) :
      ad (R.adjoint (k : G) (Z : 𝔤)) (e' i) = eigenvalue i • e' i := by
    change ⁅R.adjoint (k : G) (Z : 𝔤), R.adjoint (k : G) (e i)⁆ =
      eigenvalue i • R.adjoint (k : G) (e i)
    rw [← R.adjoint_lie]
    change R.adjoint (k : G) (ad (Z : 𝔤) (e i)) = _
    rw [he, map_smul]
  have htrace : LinearMap.trace ℝ 𝔫 (d.adCompression (R.adjoint (k : G) (Z : 𝔤))) ≤
      LinearMap.trace ℝ 𝔫 (d.adCompression (Z : 𝔤)) := by
    rw [d.trace_adCompression_eq_sum_eigen _ e eigenvalue he,
      d.trace_adCompression_eq_sum_eigen _ e' eigenvalue he']
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hlo, hhi⟩ := d.inner_starProjection_bounds (e' i) (e'.orthonormal.norm_eq_one i)
    rcases lt_trichotomy (eigenvalue i) 0 with hi | hi | hi
    · have horth := d.mem_orthogonal_nilpotent_of_ad_eigen_neg b α hroot hZ (he i) hi
      have hproj : (𝔫).starProjection (e i) = 0 := by
        change ((𝔫).orthogonalProjectionOnto (e i) : 𝔤) = 0
        rw [(𝔫).orthogonalProjectionOnto_apply_of_mem_orthogonal horth, Submodule.coe_zero]
      rw [hproj, inner_zero_right, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hi.le hlo
    · simp [hi]
    · have hmem := d.mem_nilpotent_of_ad_eigen_pos b α hpos hroot hZ (he i) hi
      rw [(𝔫).starProjection_eq_self_iff.mpr hmem, real_inner_self_eq_norm_sq,
        e.orthonormal.norm_eq_one, one_pow, mul_one]
      exact mul_le_of_le_one_right hi.le hhi
  rw [← d.two_mul_iwasawaLogDerivative_eq_trace b α hpos hroot,
    d.trace_adCompression_split b α hroot Z] at htrace
  linarith

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
