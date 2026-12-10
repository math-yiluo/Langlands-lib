import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanRootTransport
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-!
# The root space decomposition of a θ-stable Cartan subalgebra

For a θ-stable Cartan subalgebra `𝔥` of the Lie algebra `𝔤` of `R : RealReductiveGroup 𝔸 G`,
this module proves that `𝔤_ℂ` is the direct sum of `𝔥_ℂ` (the image of `ℂ ⊗ 𝔥`) and of the root
spaces `𝔤_α = R.cartanRootSpace 𝔥 α` of the roots `α`, the standard root space decomposition of
the complexified Lie algebra with respect to a Cartan subalgebra:

* `ad_sub_smul_eq_zero_of_sq`, `maxGenEigenspace_le_eigenspace`: for `Y` in a θ-stable Cartan
  subalgebra, `ad(1 ⊗ Y)` is semisimple: its generalized eigenspaces are eigenspaces. The
  adjoint of `ad(1 ⊗ Y) - c` for the positive definite Hermitian form `(X, Z) ↦ T(X, τ Z)` is
  `ad(1 ⊗ Y†) - c̄`, which commutes with it.
* `iSupIndep_cartanRootSpace_comp`: root spaces of distinct functionals are independent.
* `disjoint_range_iSup_cartanRootSpace`: `𝔥_ℂ` meets the sum of the root spaces of nonzero
  functionals trivially.
* `top_le_range_sup_iSup_cartanRootSpace`: `𝔤_ℂ = 𝔥_ℂ + Σ_α 𝔤_α`.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- `†` is an involution of `𝔤`. -/
theorem daggerLie_daggerLie' (X : R.lieAlgebra) : R.daggerLie (R.daggerLie X) = X :=
  Subtype.ext (R.dagger.apply_apply _)

/-- `T([1 ⊗ Y, X], τ Z) = T(X, τ [1 ⊗ Y†, Z])`. -/
theorem complexTraceForm_lie_complexDagger (Y : R.lieAlgebra) (X Z : R.complexLieAlgebra) :
    R.complexTraceForm ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X⁆ (R.complexDagger Z) =
      R.complexTraceForm X (R.complexDagger ⁅(1 : ℂ) ⊗ₜ[ℝ] R.daggerLie Y, Z⁆) := by
  rw [complexTraceForm_lie_left, complexDagger_lie, complexDagger_tmul, map_one,
    daggerLie_daggerLie', ← lie_skew, map_neg, neg_neg]

/-- A vector `X` with `T(X, τ X) = 0` is zero, `τ` being the conjugation `complexDagger`. -/
theorem eq_zero_of_complexTraceForm_complexDagger {X : R.complexLieAlgebra}
    (hX : R.complexTraceForm X (R.complexDagger X) = 0) : X = 0 := by
  by_contra h
  exact R.complexTraceForm_complexDagger_ne_zero h hX

/-- **Semisimplicity of `ad(1 ⊗ Y)`**: for `Y` in a `†`-stable abelian subalgebra `𝔥`, if
`(ad(1 ⊗ Y) - c)² X = 0` then `(ad(1 ⊗ Y) - c) X = 0`. -/
theorem ad_sub_smul_eq_zero_of_sq (hd : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥)
    (hab : ∀ Y ∈ 𝔥, ∀ Z ∈ 𝔥, ⁅Y, Z⁆ = 0) {Y : R.lieAlgebra} (hY : Y ∈ 𝔥) (c : ℂ)
    {X : R.complexLieAlgebra}
    (hX : ((LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y) - c • 1 :
      Module.End ℂ R.complexLieAlgebra) ^ 2) X = 0) :
    (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y) - c • 1) X = 0 := by
  set N : Module.End ℂ R.complexLieAlgebra :=
    LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y) - c • 1 with hN
  set Nd : Module.End ℂ R.complexLieAlgebra :=
    LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] R.daggerLie Y) - starRingEnd ℂ c • 1
    with hNd
  have hadj : ∀ A B, R.complexTraceForm (N A) (R.complexDagger B) =
      R.complexTraceForm A (R.complexDagger (Nd B)) := by
    intro A B
    simp only [hN, hNd, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieAlgebra.ad_apply, map_sub, LinearMap.sub_apply, complexDagger_smul, map_smul,
      LinearMap.smul_apply, Complex.conj_conj, complexTraceForm_lie_complexDagger]
  have hadj' : ∀ A B, R.complexTraceForm (Nd A) (R.complexDagger B) =
      R.complexTraceForm A (R.complexDagger (N B)) := by
    intro A B
    simp only [hN, hNd, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieAlgebra.ad_apply, map_sub, LinearMap.sub_apply, complexDagger_smul, map_smul,
      LinearMap.smul_apply, complexTraceForm_lie_complexDagger, daggerLie_daggerLie']
  have hcomm : N * Nd = Nd * N := by
    have h0 : ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, (1 : ℂ) ⊗ₜ[ℝ] R.daggerLie Y⁆ = (0 : R.complexLieAlgebra) := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, hab Y hY _ (hd Y hY), TensorProduct.tmul_zero]
    have hc : Commute (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y))
        (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] R.daggerLie Y)) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, h0, map_zero]
    have := ((hc.sub_left (Commute.smul_left (Commute.one_left _) c)).sub_right
      (Commute.smul_right (Commute.one_right _) (starRingEnd ℂ c)))
    exact this.eq
  set y := N X with hy
  have hNy : N y = 0 := by
    rw [hy, ← Module.End.mul_apply, ← sq]
    exact hX
  have hNdy : Nd y = 0 := by
    apply eq_zero_of_complexTraceForm_complexDagger
    rw [hadj', ← Module.End.mul_apply, hcomm, Module.End.mul_apply, hNy, map_zero]
    simp
  apply eq_zero_of_complexTraceForm_complexDagger
  rw [hy, hadj, ← hy, hNdy]
  simp

/-! ### The root space decomposition -/

/-- If `N² x = 0` implies `N x = 0` for every `x`, then `N^k x = 0` implies `N x = 0`. -/
private theorem apply_eq_zero_of_pow_apply_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    {N : Module.End ℂ M} (hN : ∀ x, (N ^ 2) x = 0 → N x = 0) :
    ∀ (k : ℕ) (x : M), (N ^ k) x = 0 → N x = 0
  | 0, x, hx => by
    rw [pow_zero, Module.End.one_apply] at hx
    rw [hx, map_zero]
  | k + 1, x, hx => by
    apply hN
    rw [sq, Module.End.mul_apply]
    apply apply_eq_zero_of_pow_apply_eq_zero hN k
    rw [← Module.End.mul_apply, ← pow_succ]
    exact hx

/-- Elements of a Cartan subalgebra commute. -/
theorem lie_eq_zero_of_isCartanSubalgebra (hh : R.IsCartanSubalgebra 𝔥) {Y Z : R.lieAlgebra}
    (hY : Y ∈ 𝔥) (hZ : Z ∈ 𝔥) : ⁅Y, Z⁆ = 0 := by
  have := R.isLieAbelian_of_isCartanSubalgebra hh
  exact congrArg Subtype.val (trivial_lie_zero 𝔥 𝔥 ⟨Y, hY⟩ ⟨Z, hZ⟩)

/-- The operators `ad(1 ⊗ Y)`, `Y ∈ 𝔥`, commute for a Cartan subalgebra `𝔥`. -/
theorem commute_ad_one_tmul (hh : R.IsCartanSubalgebra 𝔥) (Y Z : 𝔥) :
    Commute (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)))
      (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra))) := by
  rw [commute_iff_lie_eq, ← LieHom.map_lie, LieAlgebra.ExtendScalars.bracket_tmul,
    lie_eq_zero_of_isCartanSubalgebra hh Y.2 Z.2, TensorProduct.tmul_zero, map_zero]

/-- **The generalized eigenspaces of `ad(1 ⊗ Y)` are eigenspaces** for `Y` in a θ-stable Cartan
subalgebra. -/
theorem maxGenEigenspace_le_eigenspace (hh : R.IsThetaStableCartan 𝔥) {Y : R.lieAlgebra}
    (hY : Y ∈ 𝔥) (c : ℂ) :
    (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y)).maxGenEigenspace c ≤
      (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y)).eigenspace c := by
  intro X hX
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hX
  rw [Module.End.mem_eigenspace_iff]
  have h := apply_eq_zero_of_pow_apply_eq_zero
    (fun x hx => ad_sub_smul_eq_zero_of_sq (daggerLie_mem_of_isThetaStableCartan hh)
      (fun _ hY' _ hZ' => lie_eq_zero_of_isCartanSubalgebra hh.1 hY' hZ') hY c hx) k X hk
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h
  exact h

variable (R 𝔥) in
/-- **Simultaneous generalized eigenspaces** of the operators `ad(1 ⊗ Y)`, `Y ∈ 𝔥`, on `𝔤_ℂ`, for
a family of eigenvalues `χ : 𝔥 → ℂ`. -/
def cartanGenWeightSpace (χ : 𝔥 → ℂ) : Submodule ℂ R.complexLieAlgebra :=
  ⨅ Y : 𝔥, (LieAlgebra.ad ℂ R.complexLieAlgebra
    ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra))).maxGenEigenspace (χ Y)

/-- A root space lies in the corresponding simultaneous generalized eigenspace. -/
theorem cartanRootSpace_le_cartanGenWeightSpace (α : 𝔥 →ₗ[ℝ] ℂ) :
    R.cartanRootSpace 𝔥 α ≤ R.cartanGenWeightSpace 𝔥 α := by
  intro X hX
  rw [mem_cartanRootSpace] at hX
  simp only [cartanGenWeightSpace, Submodule.mem_iInf]
  intro Y
  apply Module.End.eigenspace_le_maxGenEigenspace
  rw [Module.End.mem_eigenspace_iff]
  exact hX Y

/-- On a simultaneous generalized eigenspace, `ad(1 ⊗ Y)` acts by the scalar `χ(Y)`. -/
theorem lie_eq_smul_of_mem_cartanGenWeightSpace (hh : R.IsThetaStableCartan 𝔥) {χ : 𝔥 → ℂ}
    {X : R.complexLieAlgebra} (hX : X ∈ R.cartanGenWeightSpace 𝔥 χ) (Y : 𝔥) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), X⁆ = χ Y • X := by
  have hX' := (Submodule.mem_iInf _).1 hX Y
  exact Module.End.mem_eigenspace_iff.1 (maxGenEigenspace_le_eigenspace hh Y.2 (χ Y) hX')

/-- A family of eigenvalues with a nonzero simultaneous generalized eigenspace is `ℝ`-linear. -/
theorem exists_eq_of_cartanGenWeightSpace_ne_bot (hh : R.IsThetaStableCartan 𝔥) {χ : 𝔥 → ℂ}
    (hχ : R.cartanGenWeightSpace 𝔥 χ ≠ ⊥) : ∃ α : 𝔥 →ₗ[ℝ] ℂ, ⇑α = χ := by
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  have h := lie_eq_smul_of_mem_cartanGenWeightSpace hh hX
  refine ⟨{ toFun := χ, map_add' := fun Y Y' => ?_, map_smul' := fun a Y => ?_ }, rfl⟩
  · apply smul_left_injective ℂ hX0
    show χ (Y + Y') • X = (χ Y + χ Y') • X
    rw [add_smul, ← h, ← h, ← h]
    show ⁅(1 : ℂ) ⊗ₜ[ℝ] ((Y : R.lieAlgebra) + (Y' : R.lieAlgebra)), X⁆ = _
    rw [TensorProduct.tmul_add]
    exact add_lie _ _ _
  · apply smul_left_injective ℂ hX0
    have hs : (1 : ℂ) ⊗ₜ[ℝ] (a • (Y : R.lieAlgebra)) =
        (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul]
    show χ (a • Y) • X = (a • χ Y) • X
    rw [← h, Complex.real_smul, mul_smul, ← h]
    show ⁅(1 : ℂ) ⊗ₜ[ℝ] (a • (Y : R.lieAlgebra)), X⁆ =
      (a : ℂ) • ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), X⁆
    rw [hs]
    exact smul_lie (R := ℂ) (a : ℂ) ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) X

/-- `ad(1 ⊗ Y)`, `Y ∈ 𝔥`, vanishes on `𝔥_ℂ`. -/
theorem lie_tmul_eq_zero_of_mem_range (hh : R.IsCartanSubalgebra 𝔥) (Y : 𝔥)
    {X : R.complexLieAlgebra}
    (hX : X ∈ LinearMap.range ((𝔥.toSubmodule.subtype).baseChange ℂ)) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), X⁆ = 0 := by
  obtain ⟨x, rfl⟩ := hX
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    rw [LinearMap.baseChange_tmul, LieAlgebra.ExtendScalars.bracket_tmul, Submodule.subtype_apply,
      lie_eq_zero_of_isCartanSubalgebra hh Y.2 y.2, TensorProduct.tmul_zero]
  | add x y hx hy =>
    have hx' : LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra))
        ((𝔥.toSubmodule.subtype).baseChange ℂ x) = 0 := hx
    have hy' : LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra))
        ((𝔥.toSubmodule.subtype).baseChange ℂ y) = 0 := hy
    show LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra))
      ((𝔥.toSubmodule.subtype).baseChange ℂ (x + y)) = 0
    rw [map_add, map_add, hx', hy', add_zero]

/-- `𝔥_ℂ` lies in the simultaneous generalized eigenspace of the eigenvalue `0`. -/
theorem range_le_cartanGenWeightSpace_zero (hh : R.IsCartanSubalgebra 𝔥) :
    LinearMap.range ((𝔥.toSubmodule.subtype).baseChange ℂ) ≤ R.cartanGenWeightSpace 𝔥 0 := by
  intro X hX
  simp only [cartanGenWeightSpace, Submodule.mem_iInf]
  intro Y
  apply Module.End.eigenspace_le_maxGenEigenspace
  rw [Module.End.mem_eigenspace_iff, Pi.zero_apply, zero_smul]
  exact lie_tmul_eq_zero_of_mem_range hh Y hX

/-- **The zero root space is contained in `𝔥_ℂ`**, as `𝔥` is self-normalizing. -/
theorem cartanRootSpace_zero_le_range (hh : R.IsCartanSubalgebra 𝔥) :
    R.cartanRootSpace 𝔥 0 ≤ LinearMap.range ((𝔥.toSubmodule.subtype).baseChange ℂ) := by
  intro Z hZ
  obtain ⟨U, V, hUV⟩ := R.exists_eq_one_tmul_add_I_tmul Z
  have hcomm (Y : 𝔥) : ⁅(Y : R.lieAlgebra), U⁆ = 0 ∧ ⁅(Y : R.lieAlgebra), V⁆ = 0 := by
    have he := (mem_cartanRootSpace (R := R) (𝔥 := 𝔥)).mp hZ Y
    let Yc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)
    rw [hUV, lie_add Yc, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul,
      LinearMap.zero_apply, zero_smul] at he
    constructor
    · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he
    · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he
  have hmem {X : R.lieAlgebra} (hX : ∀ Y : 𝔥, ⁅(Y : R.lieAlgebra), X⁆ = 0) : X ∈ 𝔥 := by
    rw [← hh.self_normalizing]
    apply (𝔥.mem_normalizer_iff X).mpr
    intro Y hY
    rw [← lie_skew, hX ⟨Y, hY⟩, neg_zero]
    exact 𝔥.zero_mem
  have hU : U ∈ 𝔥.toSubmodule := hmem fun Y => (hcomm Y).1
  have hV : V ∈ 𝔥.toSubmodule := hmem fun Y => (hcomm Y).2
  rw [hUV]
  exact add_mem ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨U, hU⟩ : 𝔥.toSubmodule), rfl⟩
    ⟨Complex.I ⊗ₜ[ℝ] (⟨V, hV⟩ : 𝔥.toSubmodule), rfl⟩

/-- **The simultaneous generalized eigenspaces are independent.** -/
theorem iSupIndep_cartanGenWeightSpace (hh : R.IsCartanSubalgebra 𝔥) :
    iSupIndep (R.cartanGenWeightSpace 𝔥) :=
  Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo _
    (fun Y Z μ => Module.End.mapsTo_maxGenEigenspace_of_comm (commute_ad_one_tmul hh Z Y) μ)

/-- **Root spaces of distinct functionals are independent.** -/
theorem iSupIndep_cartanRootSpace_comp (hh : R.IsCartanSubalgebra 𝔥) {ι : Type*}
    {r : ι → 𝔥 →ₗ[ℝ] ℂ} (hr : Function.Injective r) :
    iSupIndep fun i => R.cartanRootSpace 𝔥 (r i) :=
  ((iSupIndep_cartanGenWeightSpace hh).comp (DFunLike.coe_injective.comp hr)).mono
    fun i => cartanRootSpace_le_cartanGenWeightSpace (r i)

/-- **`𝔥_ℂ` meets the sum of the root spaces of nonzero functionals trivially.** -/
theorem disjoint_range_iSup_cartanRootSpace (hh : R.IsCartanSubalgebra 𝔥) {ι : Type*}
    {r : ι → 𝔥 →ₗ[ℝ] ℂ} (hr : ∀ i, r i ≠ 0) :
    Disjoint (LinearMap.range ((𝔥.toSubmodule.subtype).baseChange ℂ))
      (⨆ i, R.cartanRootSpace 𝔥 (r i)) := by
  refine ((iSupIndep_cartanGenWeightSpace hh) 0).mono (range_le_cartanGenWeightSpace_zero hh) ?_
  refine iSup_le fun i => (cartanRootSpace_le_cartanGenWeightSpace (r i)).trans ?_
  refine le_iSup₂_of_le (⇑(r i)) ?_ le_rfl
  intro h
  exact hr i (LinearMap.ext fun Y => congrFun h Y)

/-- **The root space decomposition spans**: `𝔤_ℂ = 𝔥_ℂ + Σ_α 𝔤_α` for a θ-stable Cartan
subalgebra `𝔥`, the sum running over a family containing every root. -/
theorem top_le_range_sup_iSup_cartanRootSpace (hh : R.IsThetaStableCartan 𝔥) {ι : Type*}
    (r : ι → 𝔥 →ₗ[ℝ] ℂ) (hr : ∀ α, R.IsCartanRoot 𝔥 α → ∃ i, r i = α) :
    ⊤ ≤ LinearMap.range ((𝔥.toSubmodule.subtype).baseChange ℂ) ⊔
      ⨆ i, R.cartanRootSpace 𝔥 (r i) := by
  rw [← Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun Y : 𝔥 => LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)))
    (fun Y Z _ => commute_ad_one_tmul hh.1 Y Z)
    (fun Y => Module.End.iSup_maxGenEigenspace_eq_top _)]
  refine iSup_le fun χ => ?_
  change R.cartanGenWeightSpace 𝔥 χ ≤ _
  by_cases hχ : R.cartanGenWeightSpace 𝔥 χ = ⊥
  · rw [hχ]
    exact bot_le
  obtain ⟨α, rfl⟩ := exists_eq_of_cartanGenWeightSpace_ne_bot hh hχ
  have hle : R.cartanGenWeightSpace 𝔥 α ≤ R.cartanRootSpace 𝔥 α := fun X hX =>
    (mem_cartanRootSpace (R := R) (𝔥 := 𝔥)).2 (lie_eq_smul_of_mem_cartanGenWeightSpace hh hX)
  by_cases hα : α = 0
  · subst hα
    exact le_sup_of_le_left (hle.trans (cartanRootSpace_zero_le_range hh.1))
  · obtain ⟨i, rfl⟩ := hr α ⟨hα, fun h => hχ (eq_bot_iff.2 (h ▸ hle))⟩
    exact le_sup_of_le_right (hle.trans (le_iSup (fun j => R.cartanRootSpace 𝔥 (r j)) i))

end RealReductiveGroup

end Langlands.RealReductive
