import Langlands.Algebra.CentralSimple.LandherrElementary
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.Instances.GeneralLinearStructure
import Langlands.Representation.RealReductive.PolarFactors

/-! # Structure of the general linear and signature unitary groups -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Mat" n:max F:max => Matrix (Fin n) (Fin n) F

section Compact

variable {A G : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem maximalCompact_le_zeroGroup (R : RealReductiveGroup A G) :
    R.maximalCompact ≤ R.zeroGroup := by
  intro g hg
  rw [R.mem_zeroGroup_iff_abs]
  intro χ hχ
  let f : G → ℝ := fun x => |(χ x : ℝ)|
  have hf : Continuous f := (Units.continuous_val.comp hχ).abs
  have hmul (x y : G) : f (x * y) = f x * f y := by
    simp only [f, map_mul, Units.val_mul, abs_mul]
  obtain ⟨k, hk, hmax⟩ := R.isCompact_maximalCompact.exists_isMaxOn
    ⟨1, R.maximalCompact.one_mem⟩ hf.continuousOn
  have hle (x : G) (hx : x ∈ R.maximalCompact) : f x ≤ 1 := by
    have h := isMaxOn_iff.mp hmax (x * k) (R.maximalCompact.mul_mem hx hk)
    rw [hmul] at h
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using h)
      (abs_pos.mpr (χ k).ne_zero)
  have hg_inv : f g * f g⁻¹ = 1 := by
    rw [← hmul, mul_inv_cancel]
    simp [f]
  refine le_antisymm (hle g hg) ?_
  calc
    1 = f g * f g⁻¹ := hg_inv.symm
    _ ≤ f g * 1 := mul_le_mul_of_nonneg_left (hle _ (R.maximalCompact.inv_mem hg)) (abs_nonneg _)
    _ = f g := mul_one _

private theorem zeroGroup_eq_top_of_cartan_conj (R : RealReductiveGroup A G) (j : G)
    (hj : ∀ g : G, R.cartan g = j * g * j⁻¹) : R.zeroGroup = ⊤ := by
  have hcartan_exp (X : R.pSpace) :
      R.cartan (R.exp (X : R.lieAlgebra)) = (R.exp (X : R.lieAlgebra))⁻¹ := by
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    have := moduleNormedRing_completeSpace A
    apply R.toUnits_injective
    rw [R.toUnits_cartan, R.cartanUnits_apply, map_inv]
    refine congrArg Inv.inv (Units.ext ?_)
    rw [AlgebraInvolution.units_val, R.coe_toUnits_exp, involution_apply_exp,
      R.mem_pSpace.mp X.property]
  obtain ⟨Φ, hΦ⟩ := (cartanDecomposition A G R).1
  refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
  obtain ⟨⟨k, X⟩, hg⟩ := Φ.surjective g
  rw [hΦ, R.cartanMap_apply] at hg
  rw [← hg]
  refine R.zeroGroup.mul_mem (maximalCompact_le_zeroGroup R k.property) ?_
  rw [R.mem_zeroGroup]
  intro χ _
  let a := R.exp (X : R.lieAlgebra)
  have hχinv : (χ a)⁻¹ = χ a := calc
    (χ a)⁻¹ = χ a⁻¹ := (map_inv χ a).symm
    _ = χ (R.cartan a) := congrArg χ (hcartan_exp X).symm
    _ = χ a := by rw [hj, map_mul, map_mul, map_inv, mul_comm (χ j), mul_inv_cancel_right]
  calc
    χ a ^ 2 = χ a * χ a := pow_two _
    _ = χ a * (χ a)⁻¹ := by rw [hχinv]
    _ = 1 := mul_inv_cancel _

end Compact

section Matrix

variable {F : Type*} [RCLike F] {n : ℕ} [IsModuleTopology ℝ (Mat n F)]

private theorem lieAlgebra_eq_top_of_toUnits_id
    (R : RealReductiveGroup (Mat n F) (GeneralLinear n F))
    (hToUnits : ∀ g, R.toUnits g = g) : R.lieAlgebra = ⊤ := by
  let := moduleNormedRing (Mat n F)
  let := moduleNormedAlgebra (Mat n F)
  have := moduleNormedRing_completeSpace (Mat n F)
  apply top_unique
  intro X _
  refine R.mem_lieAlgebra.mpr fun t => ⟨expUnit (Mat n F) (t • X), ?_⟩
  rw [hToUnits, coe_expUnit]

omit [IsModuleTopology ℝ (Mat n F)] in
private theorem exists_real_smul_one_of_star_of_commute {X : Mat n F}
    (hstar : star X = X) (hcommute : ∀ Y : Mat n F, Commute X Y) :
    ∃ t : ℝ, X = t • (1 : Mat n F) := by
  obtain ⟨c, rfl⟩ := Matrix.mem_range_scalar_of_commute_single
    (fun i j _ => (hcommute (Matrix.single i j 1)).symm)
  rcases isEmpty_or_nonempty (Fin n) with hEmpty | hNonempty
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨i⟩ := hNonempty
  have hc : star c = c := by
    simpa only [Matrix.star_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
      congrArg (fun M : Mat n F => M i i) hstar
  obtain ⟨t, rfl⟩ := RCLike.conj_eq_iff_real.mp hc
  exact ⟨t, Algebra.algebraMap_eq_smul_one t⟩

private theorem mem_splitComponent_iff_pos_smul_one
    (R : RealReductiveGroup (Mat n F) (GeneralLinear n F))
    (hToUnits : ∀ g, R.toUnits g = g) (hDagger : ∀ X, R.dagger X = star X)
    (hLie : R.lieAlgebra = ⊤) (g : GeneralLinear n F) :
    g ∈ R.splitComponent ↔ ∃ r : ℝ, 0 < r ∧ (g : Mat n F) = r • (1 : Mat n F) := by
  let := moduleNormedRing (Mat n F)
  let := moduleNormedAlgebra (Mat n F)
  have hExp (X : R.lieAlgebra) : (R.exp X : Mat n F) = NormedSpace.exp (X : Mat n F) := by
    rw [← hToUnits (R.exp X), R.coe_toUnits_exp]
  have hExpScalar (t : ℝ) :
      NormedSpace.exp (t • (1 : Mat n F)) = Real.exp t • (1 : Mat n F) := by
    simpa only [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := Mat n F) t).symm
  rw [R.mem_splitComponent]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨hstar, hcommute⟩ := R.mem_lieSplitComponent_iff_commute.mp hX
    rw [hDagger] at hstar
    obtain ⟨t, ht⟩ := exists_real_smul_one_of_star_of_commute hstar
      (fun Y => hcommute ⟨Y, by rw [hLie]; trivial⟩)
    exact ⟨Real.exp t, Real.exp_pos t, by rw [hExp, ht, hExpScalar]⟩
  · rintro ⟨r, hr, hg⟩
    let X : R.lieAlgebra := ⟨Real.log r • (1 : Mat n F), by rw [hLie]; trivial⟩
    refine ⟨X, R.mem_lieSplitComponent_iff_commute.mpr ⟨?_, ?_⟩, Units.ext ?_⟩
    · change R.dagger (Real.log r • (1 : Mat n F)) = Real.log r • (1 : Mat n F)
      rw [R.dagger.apply_smul, R.dagger.apply_one]
    · intro Y
      change Commute (Real.log r • (1 : Mat n F)) (Y : Mat n F)
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commutes _ _
    · rw [hExp, hg]
      change NormedSpace.exp (Real.log r • (1 : Mat n F)) = _
      rw [hExpScalar, Real.exp_log hr]

private theorem mem_zeroGroup_iff_norm_det
    (R : RealReductiveGroup (Mat n F) (GeneralLinear n F))
    (hToUnits : ∀ g, R.toUnits g = g) (hDagger : ∀ X, R.dagger X = star X)
    (g : GeneralLinear n F) : g ∈ R.zeroGroup ↔ ‖(g : Mat n F).det‖ = 1 := by
  let ν : Fˣ →* ℝˣ := Units.map (normHom (α := F)).toMonoidHom
  constructor
  · intro hg
    have hν : Continuous ν := (continuous_norm : Continuous (fun x : F => ‖x‖)).units_map
    have h := R.mem_zeroGroup_iff_abs.mp hg (ν.comp GeneralLinear.determinant)
      (hν.comp GeneralLinear.determinantContinuous.continuous)
    change |‖(g : Mat n F).det‖| = 1 at h
    rwa [abs_of_nonneg (norm_nonneg _)] at h
  · intro hg
    rcases isEmpty_or_nonempty (Fin n) with hEmpty | hNonempty
    · rw [show g = 1 from Subsingleton.elim _ _]
      exact R.zeroGroup.one_mem
    obtain ⟨i⟩ := hNonempty
    let d : Fin n → Fˣ := fun j => if j = i then GeneralLinear.determinant g else 1
    let k : GeneralLinear n F := CentralSimple.Landherr.diagonalUnit d
    have hdet : GeneralLinear.determinant k = GeneralLinear.determinant g := by
      apply Units.ext
      change ((CentralSimple.Landherr.diagonalUnit d : GeneralLinear n F) : Mat n F).det =
        (GeneralLinear.determinant g : F)
      rw [CentralSimple.Landherr.diagonalUnit_val, Matrix.det_diagonal]
      simp only [d, apply_ite, Units.val_one, Fintype.prod_ite_eq']
    have hk : k ∈ R.maximalCompact := by
      rw [R.mem_maximalCompact_iff_dagger_mul_self, hToUnits, hDagger,
        CentralSimple.Landherr.diagonalUnit_val]
      change (Matrix.diagonal (fun j => (d j : F))).conjTranspose * _ = 1
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      change star (d j : F) * (d j : F) = 1
      have hnorm : ‖(d j : F)‖ = 1 := by
        by_cases hj : j = i
        · rw [show d j = GeneralLinear.determinant g from ite_eq_left hj]
          exact hg
        · simp only [d, ite_eq_right hj, Units.val_one, norm_one]
      rw [RCLike.star_def, RCLike.conj_mul, hnorm, RCLike.ofReal_one, one_pow]
    have hdet_one : (↑(g * k⁻¹) : Mat n F).det = 1 := by
      change ((GeneralLinear.determinant (g * k⁻¹) : Fˣ) : F) = 1
      rw [map_mul, map_inv, hdet, mul_inv_cancel, Units.val_one]
    have hcommutator := CentralSimple.Landherr.mem_commutator_of_det_eq_one
      (by norm_num : (2 : F) ≠ 0) _ hdet_one
    rw [R.mem_zeroGroup]
    intro χ hχ
    have hχdet : χ (g * k⁻¹) = 1 := Abelianization.commutator_subset_ker χ hcommutator
    rw [map_mul, map_inv, mul_inv_eq_one] at hχdet
    rw [hχdet]
    exact R.mem_zeroGroup.mp (maximalCompact_le_zeroGroup R hk) χ hχ

end Matrix

local notation "PlaceMat" n:max => Unit → Mat n ℂ

private theorem signatureFormGroup_zeroGroup_eq_top {n : ℕ}
    {σ : AlgebraInvolution ℝ (PlaceMat n)} {J : Mat n ℂ}
    (hJ : star J = J) (hσ : ∀ X, σ X () = J * star (X ()) * J) :
    (signatureFormGroup n σ J hJ hσ).zeroGroup = ⊤ := by
  let j : PlaceMat n := fun _ => J
  have hjstar : star j = j := by
    funext i
    exact hJ
  have hjj : j * j = 1 := by
    funext i
    exact signatureForm_mul_self hσ
  let u : (PlaceMat n)ˣ := ⟨j, j, hjj, hjj⟩
  have hu : u ∈ σ.unitary := by
    apply (signatureForm_mem_unitary_iff hσ u).mpr
    change j * j * star j * j = 1
    rw [hjstar, hjj, one_mul, hjj]
  let k : σ.unitary := ⟨u, hu⟩
  apply zeroGroup_eq_top_of_cartan_conj _ k
  intro g
  apply Subtype.ext
  apply Units.ext
  exact signatureFormGroup_cartan_val hJ hσ g

/-- The fixed subgroups, absolute determinant kernels, split components and Lie algebras
of the real and complex general linear groups, and the zero groups of the signature
unitary groups. -/
theorem generalLinearStructure : GeneralLinearStructureStatement := by
  intro n
  have hReal := lieAlgebra_eq_top_of_toUnits_id (glReal n) (glReal.toUnits_apply n)
  have hComplex := lieAlgebra_eq_top_of_toUnits_id (glComplex n) (glComplex.toUnits_apply n)
  refine ⟨⟨?_, ?_, ?_, hReal⟩, ⟨?_, ?_, ?_, hComplex⟩, ?_, ?_⟩
  · intro g
    rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self, glReal.toUnits_apply,
      glReal.dagger_apply]
  · intro g
    simpa only [Real.norm_eq_abs] using
      mem_zeroGroup_iff_norm_det (glReal n) (glReal.toUnits_apply n) (fun _ => rfl) g
  · exact mem_splitComponent_iff_pos_smul_one (glReal n) (glReal.toUnits_apply n)
      (fun _ => rfl) hReal
  · intro g
    rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self, glComplex.toUnits_apply,
      glComplex.dagger_apply]
  · exact mem_zeroGroup_iff_norm_det (glComplex n) (glComplex.toUnits_apply n) (fun _ => rfl)
  · exact mem_splitComponent_iff_pos_smul_one (glComplex n) (glComplex.toUnits_apply n)
      (fun _ => rfl) hComplex
  · intro p
    exact signatureFormGroup_zeroGroup_eq_top (signatureMatrix_star n p) (fun _ => rfl)
  · exact signatureFormGroup_zeroGroup_eq_top (signatureMatrix_star n (n - 1)) (fun _ => rfl)

end Langlands.RealReductive
