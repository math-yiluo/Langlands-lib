import Langlands.Representation.RealReductive.CartanNilradicalLangRegular
import Langlands.Representation.RealReductive.CartanRegularFactors
import Langlands.Representation.RealReductive.CartanRootDecomposition
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.JacquetModuleSplitCartan
import Langlands.Representation.RealReductive.NilradicalDeterminant
import Langlands.Representation.RealReductive.ParabolicCenterProjection
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # The nilradical determinant in Cartan root coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup Langlands.Algebra
open scoped TensorProduct Classical

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

private theorem eigenspace_le_cartanRootSpaces (h𝔥 : R.IsCartanSubalgebra 𝔥)
    (H : 𝔥) (μ : ℂ) :
    (R.cartanAdjointEndomorphism H).eigenspace μ ≤
      ⨆ α : 𝔥 →ₗ[ℝ] ℂ, ⨆ _ : α H = μ, R.cartanRootSpace 𝔥 α := by
  let D := R.cartanAdjointEndomorphism H
  let U := ⨆ α : 𝔥 →ₗ[ℝ] ℂ, ⨆ _ : α H = μ, R.cartanRootSpace 𝔥 α
  let V := ⨆ c ∈ {c : ℂ | c ≠ μ}, D.eigenspace c
  have hle (α : 𝔥 →ₗ[ℝ] ℂ) : R.cartanRootSpace 𝔥 α ≤ D.eigenspace (α H) :=
    fun _ hZ => Module.End.mem_eigenspace_iff.mpr ((R.mem_cartanRootSpace 𝔥).mp hZ H)
  have hu : U ≤ D.eigenspace μ := iSup_le fun α => iSup_le fun he => he ▸ hle α
  have htop : ⊤ ≤ U ⊔ V := by
    rw [← R.iSup_cartanRootSpace_eq_top h𝔥]
    refine iSup_le fun α => ?_
    by_cases h : α H = μ
    · exact le_sup_of_le_left (le_iSup₂_of_le α h le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le (α H) h (hle α))
  have hd : Disjoint (D.eigenspace μ) V := D.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (htop (Submodule.mem_top (x := x)))
  have hz' : z ∈ D.eigenspace μ := by simpa using (D.eigenspace μ).sub_mem hx (hu hy)
  rw [Submodule.disjoint_def.mp hd z hz' hz, add_zero]
  exact hy

variable (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (had : ∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
      ((H₀ : R.lieAlgebra) : 𝔸) = ((P.regularElement : P.splitPart) : 𝔸) → 0 < (α H₀).re)

include h𝔥 hSplit hΦ had in
/-- For an adapted positive system, the complex nilradical is the sum of the positive
nonimaginary Cartan root spaces. -/
theorem complexNilradical_eq_iSup_cartanRootSpace :
    P.complexNilradical.toSubmodule =
      ⨆ α ∈ Φ.filter (fun α => ¬ R.IsImaginaryCartanRoot 𝔥 α), R.cartanRootSpace 𝔥 α := by
  let H : 𝔥 := ⟨P.regularLie, P.regularLie_mem_of_splitPart_eq hSplit⟩
  refine le_antisymm ?_ ?_
  · rw [P.complexNilradical_toSubmodule, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ P.nilradical.comap R.lieAlgebra.toSubmodule.subtype at hx
    rw [P.nilradical_eq_map_iwasawaNilpotentSpace,
      Submodule.comap_map_eq_of_injective R.lieAlgebra.toSubmodule.injective_subtype] at hx
    change x ∈ ⨆ μ : {t : ℝ // 0 < t},
      (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ.val at hx
    change (1 : ℂ) ⊗ₜ[ℝ] x ∈ _
    refine Submodule.iSup_induction (motive := fun y => (1 : ℂ) ⊗ₜ[ℝ] y ∈ _) _ hx ?_ ?_ ?_
    · intro μ y hy
      have he : (1 : ℂ) ⊗ₜ[ℝ] y ∈ (R.cartanAdjointEndomorphism H).eigenspace (μ.val : ℂ) :=
        Module.End.mem_eigenspace_iff.mpr (P.regularComplex_lie_tmul 1 hy)
      refine (eigenspace_le_cartanRootSpaces h𝔥.1 H (μ.val : ℂ)).trans ?_ he
      refine iSup_le fun α => iSup_le fun hα => ?_
      by_cases hbot : R.cartanRootSpace 𝔥 α = ⊥
      · rw [hbot]; exact bot_le
      have hp : 0 < (α H).re := by rw [hα, Complex.ofReal_re]; exact μ.property
      have hr : R.IsCartanRoot 𝔥 α := ⟨fun h => by simp [h] at hp, hbot⟩
      have hn : ¬ R.IsImaginaryCartanRoot 𝔥 α := fun hi => hp.ne' (hi.2 H)
      have hm : α ∈ Φ := by
        rcases (hΦ.1 α).mp hr with h | h
        · exact h
        by_cases hi : R.IsImaginaryCartanRoot 𝔥 (-α)
        · have hz := hi.2 H
          simp only [LinearMap.neg_apply, Complex.neg_re] at hz
          linarith
        have hneg := had (-α) h hi H rfl
        simp only [LinearMap.neg_apply, Complex.neg_re] at hneg
        linarith
      exact le_iSup₂_of_le α (Finset.mem_filter.mpr ⟨hm, hn⟩) le_rfl
    · rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    · intro y z hy hz
      rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hy hz
  · refine iSup_le fun α => iSup_le fun hα Z hZ => ?_
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hα
    exact P.mem_complexNilradical_of_lie_eq_smul ((R.mem_cartanRootSpace 𝔥).mp hZ H)
      (had α hm hn H rfl)

private def nilInclusion : P.nilradical →ₗ[ℝ] R.lieAlgebra :=
  P.nilradical.subtype.codRestrict R.lieAlgebra.toSubmodule fun X => by
    have hle : P.nilradical ≤ R.lieAlgebra.toSubmodule := by
      rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
      exact inf_le_left
    exact hle X.property

private theorem nilInclusion_range :
    LinearMap.range (P.nilInclusion.baseChange ℂ) = P.complexNilradical.toSubmodule := by
  have he : LinearMap.range P.nilInclusion = P.nilradical.comap R.lieAlgebra.incl.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · exact fun h => ⟨⟨(x : 𝔸), h⟩, rfl⟩
  exact BaseChangeEigenvectors.range_baseChange_eq he

private theorem nilInclusion_ad (z : P.leviSubgroup) (x : ℂ ⊗[ℝ] P.nilradical) :
    (P.nilInclusion.baseChange ℂ) (((P.nilradicalLeviAd z).toLinearMap.baseChange ℂ) x) =
      R.complexAdjoint (z : G) (P.nilInclusion.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      R.complexAdjoint_tmul]
    rfl

set_option maxHeartbeats 800000 in
include h𝔥 hSplit hΦ had in
/-- The determinant of the real restriction of `Ad(h) - r` to the nilradical is the product
of the corresponding shifted Cartan characters. -/
theorem det_nilradicalLeviAd_sub_smul_id (h : R.cartanSubgroup 𝔥) (z : P.leviSubgroup)
    (hz : (z : G) = ((h : R.zeroGroup) : G)) (r : ℝ) :
    ((LinearMap.det ((P.nilradicalLeviAd z).toLinearMap - r • (LinearMap.id : Module.End ℝ P.nilradical)) : ℝ) : ℂ) =
      ∏ α ∈ Φ.filter (fun α => ¬ R.IsImaginaryCartanRoot 𝔥 α),
        (((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) - r) := by
  let S := Φ.filter (fun α => ¬ R.IsImaginaryCartanRoot 𝔥 α)
  let W := R.cartanRootSpace 𝔥
  let U := ⨆ α ∈ (S : Set (𝔥 →ₗ[ℝ] ℂ)), W α
  let ι := P.nilInclusion.baseChange ℂ
  have hi : Function.Injective ι := by
    unfold ι
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _
      (fun x y hxy => Subtype.ext (congrArg (fun t : R.lieAlgebra => (t : 𝔸)) hxy))
  have he : LinearMap.range ι = U := P.nilInclusion_range.trans
    (P.complexNilradical_eq_iSup_cartanRootSpace h𝔥 hSplit hΦ had)
  let e := (LinearEquiv.ofInjective ι hi).trans (LinearEquiv.ofEq _ _ he)
  have hind : iSupIndep fun α : (S : Set (𝔥 →ₗ[ℝ] ℂ)) => W α :=
    (R.iSupIndep_cartanRootSpace h𝔥.1).comp Subtype.val_injective
  have hint := DirectSum.isInternal_biSup_submodule_of_iSupIndep (A := W) (S : Set _) hind
  let v := fun i : (S : Set (𝔥 →ₗ[ℝ] ℂ)) => (Module.finBasis ℂ (W i)).map
    (Submodule.comapSubtypeEquivOfLe (show W i ≤ U from le_biSup W i.property)).symm
  let b₀ : Module.Basis _ ℂ U := hint.collectedBasis v
  let b := b₀.map e.symm
  let F := (P.nilradicalLeviAd z).toLinearMap - r • (LinearMap.id : Module.End ℝ P.nilradical)
  let χ := fun α => ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) - r
  have hr (i : (S : Set (𝔥 →ₗ[ℝ] ℂ))) : R.IsCartanRoot 𝔥 i :=
    (hΦ.1 i).mpr (.inl (Finset.mem_filter.mp i.property).1)
  have hact : ∀ x, F.baseChange ℂ (b x) = χ x.1 • b x := by
    intro x
    have hx : ι (b x) = (b₀ x : R.complexLieAlgebra) :=
      congrArg Subtype.val (e.apply_symm_apply (b₀ x))
    have hm : ι (b x) ∈ W x.1 := by rw [hx]; exact hint.collectedBasis_mem v x
    apply hi
    simp only [F, ι, LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      P.nilInclusion_ad, hz]
    rw [complexAdjoint_eq_rootCharacter_smul h𝔥 (hr x.1) h hm, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
    exact (sub_smul _ _ _).symm
  change algebraMap ℝ ℂ (LinearMap.det F) = ∏ α ∈ S, χ α
  rw [← LinearMap.det_baseChange, ← LinearMap.det_toMatrix b]
  have hdiag : LinearMap.toMatrix b b (F.baseChange ℂ) = Matrix.diagonal fun x => χ x.1 := by
    ext x y
    rw [LinearMap.toMatrix_apply, hact, map_smul, b.repr_self, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hdim (i : (S : Set (𝔥 →ₗ[ℝ] ℂ))) : Module.finrank ℂ (W i) = 1 :=
      (R.finrank_cartanRootSpace_eq_one h𝔥 (hr i))
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdim, pow_one]
  exact (Finset.prod_subtype S (fun _ => Iff.rfl) χ).symm

private theorem abs_det_nilradicalLeviAd (z : P.leviSubgroup) :
    |LinearMap.det (P.nilradicalLeviAd z).toLinearMap| = Real.exp (2 * P.rho (P.splitCoord z)) := by
  let s : P.inducingSubgroup := ⟨z, P.leviSubgroup_le_inducingSubgroup z.property⟩
  have hs : P.inducingLevi s = z := Subtype.ext
    (P.inducingLevi_eq z.property (P.nilradicalSubgroup.one_mem) (mul_one (z : G)))
  have he : (P.nilradicalLeviAd z).toLinearMap = P.nilradicalAd s := by
    ext x
    change (P.nilradicalLeviAd z x : 𝔸) = R.ad (z : G) x
    rw [P.coe_nilradicalLeviAd, unitConjugation_apply, R.ad_apply]
  rw [he, ← P.nilradicalDet_apply]
  have hsq := P.nilradicalDet_sq s
  rw [hs] at hsq
  apply (sq_eq_sq₀ (abs_nonneg _) (Real.exp_pos _).le).mp
  rw [sq_abs, hsq, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

include h𝔥 hSplit hΦ had in
/-- The Lang Jacobian at the inverse Cartan element, with the modular factor separated. -/
theorem nilradicalLangJacobian_inv_eq_prod (h : R.cartanSubgroup 𝔥) (z : P.leviSubgroup)
    (hz : (z : G) = ((h : R.zeroGroup) : G)) :
    P.nilradicalLangJacobian z⁻¹ = Real.exp (2 * P.rho (P.splitCoord z)) *
      ∏ α ∈ Φ.filter (fun α => ¬ R.IsImaginaryCartanRoot 𝔥 α),
        ‖1 - ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ)⁻¹‖ := by
  have hdet := P.det_nilradicalLeviAd_sub_smul_id h𝔥 hSplit hΦ had h z hz
  have h0 := congrArg norm (hdet 0)
  have h1 := congrArg norm (hdet 1)
  simp only [zero_smul, sub_zero, Complex.ofReal_zero, one_smul, Complex.ofReal_one,
    Complex.norm_real, norm_prod, Real.norm_eq_abs] at h0 h1
  rw [nilradicalLangJacobian, nilradicalLangLinear, inv_inv, h1, ← P.abs_det_nilradicalLeviAd,
    h0, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← norm_mul, mul_sub, mul_one, mul_inv_cancel₀ (Units.ne_zero _)]

end Langlands.RealReductive.ParabolicPair
