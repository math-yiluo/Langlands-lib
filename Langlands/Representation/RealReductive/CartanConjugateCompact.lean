import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.ThetaStableCartanRootDecomposition
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous

/-!
# Cartan elements conjugate into a compact set

For a linear real reductive group `R` of inner type and a θ-stable Cartan subalgebra `𝔥` with
Cartan subgroup `H ⊆ ⁰G`, the elements `h ∈ H` with `y⁻¹ h y ∈ C` for some `y ∈ G` lie in a
compact subset of `H` whenever `C ⊆ G` is compact
(`exists_isCompact_cartanSubgroup_of_conj_mem`).

The proof bounds root characters by eigenvalues. For a root `α` and `Z ≠ 0` in the root space
`𝔤_α`, `Ad(h) Z = ξ_α(h) Z`, so `ξ_α(h)` is an eigenvalue of `Ad(y⁻¹ h y)` with eigenvector
`Ad(y⁻¹) Z`; the eigenvalues of `Ad(g)` are bounded on compact sets of `g`
(`exists_bound_eigenvalue_complexAdjoint`, through the matrix of `Ad(g)` in a basis). Applied
to `h` and `h⁻¹` this bounds `|ξ_α(h)|` above and below. Writing `h = t exp X` with `t` in the
compact part `T` of `H` and `X ∈ 𝔥 ∩ 𝔭 ∩ ⁰𝔤`, `|ξ_α(t)| = 1` since `T` is compact, and
`|ξ_α(exp X)| = e^{Re α(X)}`. So `Re α(X)` is bounded for every root. An `X ∈ 𝔥 ∩ 𝔭` with
`Re α(X) = 0` for all roots has `α(X) = 0` for all roots (roots are real on `𝔥 ∩ 𝔭`), hence is
central in `𝔤` (`mem_center_of_forall_cartanRoot_eq_zero`, by the root space decomposition), hence
lies in `𝔞_G ∩ ⁰𝔤 = 0`. The map `X ↦ (Re α(X))_α` is therefore injective on `𝔥 ∩ 𝔭 ∩ ⁰𝔤`, and
the bounded `X` form a compact set.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- An eigenvalue of a complex square matrix is bounded by the sum of the norms of its
entries. -/
theorem norm_le_sum_norm_of_mulVec_eq_smul {n : Type*} [Fintype n] (M : Matrix n n ℂ)
    {c : n → ℂ} (hc : c ≠ 0) {l : ℂ} (h : M.mulVec c = l • c) :
    ‖l‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  have : Nonempty n := ⟨j₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => ‖c i‖)
  have hpos : 0 < ‖c i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj₀) (hi j₀)
  have hrow : l * c i = ∑ j, M i j * c j := by
    have := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h1 : ‖l‖ * ‖c i‖ ≤ (∑ j, ‖M i j‖) * ‖c i‖ := by
    rw [← norm_mul, hrow, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hi j) (norm_nonneg _)
  have h2 : ∑ j, ‖M i j‖ ≤ ∑ i, ∑ j, ‖M i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
      (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
  exact (le_of_mul_le_mul_right h1 hpos).trans h2

/-- A continuous character of a compact group into `ℂˣ` has values of modulus one. -/
theorem norm_eq_one_of_compactSpace {T : Type*} [Group T] [TopologicalSpace T] [CompactSpace T]
    (χ : T →* ℂˣ) (hχ : Continuous χ) (t : T) : ‖(χ t : ℂ)‖ = 1 := by
  let f (z : T) := ‖(χ z : ℂ)‖
  have hf : Continuous f := (Units.continuous_val.comp hχ).norm
  obtain ⟨B, hB⟩ := (isCompact_range hf).bddAbove
  have hLe (z : T) : f z ≤ 1 := by
    by_contra! hz
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B hz
    have hBound : f (z ^ m) ≤ B := hB ⟨z ^ m, rfl⟩
    simp only [f, map_pow, Units.val_pow_eq_pow_val, norm_pow] at hBound
    exact (not_lt_of_ge hBound) hm
  have hInv := hLe t⁻¹
  simp only [f, map_inv, Units.val_inv_eq_inv_val, norm_inv] at hInv
  exact le_antisymm (hLe t) ((inv_le_one₀ (norm_pos_iff.mpr (χ t).ne_zero)).mp hInv)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- On a compact subset of `G` the eigenvalues of `Ad(g)` on `𝔤_ℂ` are uniformly bounded. -/
theorem exists_bound_eigenvalue_complexAdjoint {C : Set G} (hC : IsCompact C) :
    ∃ B : ℝ, ∀ g ∈ C, ∀ (l : ℂ) (Z : R.complexLieAlgebra), Z ≠ 0 →
      R.complexAdjoint g Z = l • Z → ‖l‖ ≤ B := by
  let b := Module.finBasis ℂ R.complexLieAlgebra
  let M : G → Matrix (Fin (Module.finrank ℂ R.complexLieAlgebra))
      (Fin (Module.finrank ℂ R.complexLieAlgebra)) ℂ := fun g =>
    LinearMap.toMatrix b b (R.complexAdjoint g).toLinearEquiv.toLinearMap
  have hcont : Continuous fun g => ∑ i, ∑ j, ‖M g i j‖ := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    simp only [M, LinearMap.toMatrix_apply]
    exact (R.continuous_apply_complexAdjoint (b.coord i) (b j)).norm
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, fun g hg l Z hZ hl => ?_⟩
  have hc : (b.repr Z : Fin (Module.finrank ℂ R.complexLieAlgebra) → ℂ) ≠ 0 := by
    intro h0
    apply hZ
    have : b.repr Z = 0 := Finsupp.ext fun i => congrFun h0 i
    simpa using this
  have hM : (M g).mulVec (b.repr Z : Fin (Module.finrank ℂ R.complexLieAlgebra) → ℂ) =
      l • (b.repr Z : Fin (Module.finrank ℂ R.complexLieAlgebra) → ℂ) := by
    simp only [M]
    rw [LinearMap.toMatrix_mulVec_repr]
    change ⇑(b.repr (R.complexAdjoint g Z)) = _
    rw [hl, map_smul, Finsupp.coe_smul]
  exact (norm_le_sum_norm_of_mulVec_eq_smul (M g) hc hM).trans
    ((Real.le_norm_self _).trans (hB g hg))

/-- If `y⁻¹ h y` lies in a compact set `C`, the root character values `ξ_α(h)` are bounded by
a constant depending only on `C`: `ξ_α(h)` is an eigenvalue of `Ad(y⁻¹ h y)`. -/
theorem exists_bound_cartanRootCharacter_of_conj_mem {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsThetaStableCartan 𝔥) {C : Set G} (hC : IsCompact C) :
    ∃ B : ℝ, ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.IsCartanRoot 𝔥 α → ∀ (h : R.cartanSubgroup 𝔥) (y : G),
      y⁻¹ * ((h : R.zeroGroup) : G) * y ∈ C → ‖(R.cartanRootCharacter 𝔥 α h : ℂ)‖ ≤ B := by
  obtain ⟨B, hB⟩ := R.exists_bound_eigenvalue_complexAdjoint hC
  refine ⟨B, fun α hα h y hy => ?_⟩
  obtain ⟨Z, hZ, hZ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have hZ' := complexAdjoint_eq_cartanRootCharacter_smul h𝔥 hα h hZ
  have key (a b : G) (W : R.complexLieAlgebra) :
      R.complexAdjoint (a * b) W = R.complexAdjoint a (R.complexAdjoint b W) := by
    rw [map_mul]
    rfl
  refine hB _ hy _ (R.complexAdjoint y⁻¹ Z) ?_ ?_
  · intro h0
    exact hZ₀ ((R.complexAdjoint y⁻¹).injective (h0.trans (map_zero _).symm))
  · have hone : R.complexAdjoint y (R.complexAdjoint y⁻¹ Z) = Z := by
      rw [← key, mul_inv_cancel, map_one]
      rfl
    rw [key, hone, key, hZ', map_smul]

/-- An element of a θ-stable Cartan subalgebra on which every root vanishes is central. -/
theorem mem_center_of_forall_cartanRoot_eq_zero {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsThetaStableCartan 𝔥) (X : 𝔥) (hX : ∀ α, R.IsCartanRoot 𝔥 α → α X = 0) :
    (X : R.lieAlgebra) ∈ LieAlgebra.center ℝ R.lieAlgebra := by
  have had (Z : R.complexLieAlgebra) : ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), Z⁆ = 0 := by
    have hZ := top_le_range_sup_iSup_cartanRootSpace h𝔥
      (fun α : {α // R.IsCartanRoot 𝔥 α} => (α : 𝔥 →ₗ[ℝ] ℂ)) (fun α hα => ⟨⟨α, hα⟩, rfl⟩)
      (Submodule.mem_top (x := Z))
    let N : Submodule ℂ R.complexLieAlgebra :=
      LinearMap.ker (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)))
    have hle : LinearMap.range ((𝔥.toSubmodule.subtype).baseChange ℂ) ⊔
        ⨆ α : {α // R.IsCartanRoot 𝔥 α}, R.cartanRootSpace 𝔥 (α : 𝔥 →ₗ[ℝ] ℂ) ≤ N := by
      refine sup_le (fun W hW => ?_) (iSup_le fun α W hW => ?_)
      · exact LinearMap.mem_ker.mpr (lie_tmul_eq_zero_of_mem_range h𝔥.1 X hW)
      · rw [LinearMap.mem_ker, LieAlgebra.ad_apply, (R.mem_cartanRootSpace 𝔥).mp hW X, hX α α.2,
          zero_smul]
    have h := LinearMap.mem_ker.mp (hle hZ)
    rwa [LieAlgebra.ad_apply] at h
  refine (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mpr fun Y => ?_
  have h1 : (1 : ℂ) ⊗ₜ[ℝ] ⁅(X : R.lieAlgebra), Y⁆ = 0 := by
    have h := had ((1 : ℂ) ⊗ₜ[ℝ] Y)
    rwa [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at h
  rw [← lie_skew, R.eq_zero_of_one_tmul_eq_zero h1, neg_zero]

/-- **Cartan elements conjugate into a compact set lie in a compact set**: for `R` of inner type,
a θ-stable Cartan subalgebra `𝔥` and a compact `C ⊆ G`, the `h ∈ H` with `y⁻¹ h y ∈ C` for
some `y ∈ G` lie in a compact subset of `H`. -/
theorem exists_isCompact_cartanSubgroup_of_conj_mem (hI : R.IsInnerType)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥) {C : Set G}
    (hC : IsCompact C) :
    ∃ K : Set (R.cartanSubgroup 𝔥), IsCompact K ∧ ∀ (h : R.cartanSubgroup 𝔥) (y : G),
      y⁻¹ * ((h : R.zeroGroup) : G) * y ∈ C → h ∈ K := by
  obtain ⟨B₁, hB₁⟩ := R.exists_bound_cartanRootCharacter_of_conj_mem h𝔥 hC
  obtain ⟨B₂, hB₂⟩ := R.exists_bound_cartanRootCharacter_of_conj_mem h𝔥 hC.inv
  set B := max (max B₁ B₂) 1 with hBdef
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔥
  let := moduleNormedRing 𝔸
  have : T2Space 𝔸 := inferInstance
  have : IsTopologicalAddGroup 𝔸 := IsModuleTopology.isTopologicalAddGroup ℝ 𝔸
  have : IsTopologicalAddGroup R.lieAlgebra :=
    inferInstanceAs (IsTopologicalAddGroup R.lieAlgebra.toSubmodule)
  have : ContinuousSMul ℝ R.lieAlgebra :=
    inferInstanceAs (ContinuousSMul ℝ R.lieAlgebra.toSubmodule)
  have : T2Space R.lieAlgebra := Topology.IsEmbedding.subtypeVal.t2Space
  let Φ := (finite_cartanRoots h𝔥.1).toFinset
  let V := R.cartanSplitSubspace 𝔥
  let ι : V →ₗ[ℝ] 𝔥 :=
    { toFun := fun X => ⟨X.1, X.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Λ : V →ₗ[ℝ] (Φ → ℝ) := LinearMap.pi fun α => Complex.reLm ∘ₗ ((α : 𝔥 →ₗ[ℝ] ℂ) ∘ₗ ι)
  have hker : LinearMap.ker Λ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun X hX => ?_
    have hre (α : 𝔥 →ₗ[ℝ] ℂ) (hα : α ∈ Φ) : (α (ι X)).re = 0 :=
      congrFun (LinearMap.mem_ker.mp hX) ⟨α, hα⟩
    have hzero (α : 𝔥 →ₗ[ℝ] ℂ) (hα : R.IsCartanRoot 𝔥 α) : α (ι X) = 0 :=
      Complex.ext (hre α ((Set.Finite.mem_toFinset (finite_cartanRoots h𝔥.1)).mpr hα))
        (cartanRoot_im_eq_zero_of_mem_pSpace h𝔥 hα (ι X) X.2.2.1)
    have hc := R.mem_center_of_forall_cartanRoot_eq_zero h𝔥 (ι X) hzero
    exact Subtype.ext (R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hI
      ⟨X.2.2.1, hc⟩ X.2.2.2)
  let c := Real.log B
  let box : Set (Φ → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-c) c
  have hKv : IsCompact (Λ ⁻¹' box) :=
    (LinearMap.isClosedEmbedding_of_injective hker).isCompact_preimage
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have : CompactSpace (R.cartanCompactPart 𝔥) :=
    isCompact_iff_compactSpace.mp (R.isCompact_cartanCompactPart 𝔥)
  refine ⟨e '' (Set.univ ×ˢ (Λ ⁻¹' box)), (isCompact_univ.prod hKv).image e.continuous,
    fun h y hy => ?_⟩
  obtain ⟨⟨t, X⟩, rfl⟩ := e.surjective h
  refine ⟨(t, X), ⟨Set.mem_univ _, fun α _ => ?_⟩, rfl⟩
  have hα : R.IsCartanRoot 𝔥 (α : 𝔥 →ₗ[ℝ] ℂ) := (Set.Finite.mem_toFinset (finite_cartanRoots h𝔥.1)).mp α.2
  let incl : R.cartanCompactPart 𝔥 →* R.cartanSubgroup 𝔥 :=
    Subgroup.inclusion (inf_le_left : R.cartanCompactPart 𝔥 ≤ R.cartanSubgroup 𝔥)
  have hinc : Continuous incl := continuous_induced_rng.mpr continuous_subtype_val
  have hξt : ‖(R.cartanRootCharacter 𝔥 α (incl t) : ℂ)‖ = 1 :=
    norm_eq_one_of_compactSpace ((R.cartanRootCharacter 𝔥 α).comp incl)
      ((R.continuous_cartanRootCharacter 𝔥 α).comp hinc) t
  have hXH : ((((incl t)⁻¹ * e (t, X) : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) =
      R.exp ((ι X : 𝔥) : R.lieAlgebra) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv, he]
    exact inv_mul_cancel_left (((t : R.zeroGroup) : G)) _
  have hξX := cartanRootCharacter_eq_exp_of_coe_eq_exp h𝔥 hα (ι X) _ hXH
  have hsplit : (R.cartanRootCharacter 𝔥 α (e (t, X)) : ℂ) =
      R.cartanRootCharacter 𝔥 α (incl t) * Complex.exp (α.1 (ι X)) := by
    rw [← hξX, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  have hnorm : ‖(R.cartanRootCharacter 𝔥 α (e (t, X)) : ℂ)‖ = Real.exp (α.1 (ι X)).re := by
    rw [hsplit, norm_mul, hξt, one_mul, Complex.norm_exp]
  have h1 : Real.exp (α.1 (ι X)).re ≤ B := by
    rw [← hnorm]
    exact (hB₁ α hα _ y hy).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h2 : Real.exp (-(α.1 (ι X)).re) ≤ B := by
    have hy' : y⁻¹ * ((((e (t, X))⁻¹ : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) * y ∈ C⁻¹ := by
      rw [Set.mem_inv]
      convert hy using 1
      simp [mul_assoc]
    have h := hB₂ α hα _ y hy'
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, hnorm, ← Real.exp_neg] at h
    exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hc1 := (Real.le_log_iff_exp_le hB0).mpr h1
  have hc2 := (Real.le_log_iff_exp_le hB0).mpr h2
  change (α.1 (ι X)).re ∈ Set.Icc (-c) c
  exact ⟨by linarith, hc1⟩

end Langlands.RealReductive.RealReductiveGroup
