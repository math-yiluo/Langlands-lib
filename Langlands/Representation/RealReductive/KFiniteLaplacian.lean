import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # A `K`-invariant Laplacian on the Harish-Chandra module -/

noncomputable section
set_option autoImplicit false

open Set Topology Filter InnerProductSpace
open scoped Matrix
open Langlands.Analysis

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- A sum of squares is unchanged by an orthogonal change of the summands: if `D' a = ∑ b, o b a • D b`
and the complex matrix `o` satisfies `o oᵀ = 1`, that is `∑ a, o b a * o c a = δ_bc` (no complex
conjugation), then `∑ a, D' a * D' a = ∑ b, D b * D b`. -/
theorem sum_mul_self_orthogonal {E : Type*} [Ring E] [Algebra ℂ E] {N : ℕ} (D : Fin N → E)
    (o : Fin N → Fin N → ℂ) (ho : ∀ b c, ∑ a, o b a * o c a = if b = c then 1 else 0) :
    ∑ a, (∑ b, o b a • D b) * (∑ c, o c a • D c) = ∑ b, D b * D b := by
  have h1 : ∀ a, (∑ b, o b a • D b) * (∑ c, o c a • D c) =
      ∑ b, ∑ c, (o b a * o c a) • (D b * D c) := fun a => by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ho, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The symmetrized trace form `⟨X, Y⟩ = Tr(L_{X† Y}) + Tr(L_{Y† X})` of the involution `R.dagger`
of `𝔸` (`involutionTraceForm`), restricted to `𝔤`. -/
abbrev lieTraceForm (X Y : R.lieAlgebra) : ℝ :=
  involutionTraceForm R.dagger (X : 𝔸) (Y : 𝔸)

theorem lieTraceForm_comm (X Y : R.lieAlgebra) : R.lieTraceForm X Y = R.lieTraceForm Y X :=
  involutionTraceForm_comm _ _ _

/-- `𝔤` has a basis orthonormal for the trace form, one of whose vectors is proportional to a
given nonzero `X`. -/
theorem exists_basis_orthonormal_smul (X : R.lieAlgebra) (hX : X ≠ 0) :
    ∃ (N : ℕ) (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (i₀ : Fin N) (c : ℝ),
      (∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) ∧ X = c • Y i₀ := by
  let B := involutionTraceForm R.dagger
  have hpos (X : R.lieAlgebra) (hX : X ≠ 0) : 0 < B (X : 𝔸) X :=
    involutionTraceForm_self_pos R.dagger_isPositive (by
      intro h
      exact hX (Subtype.ext h))
  let core : InnerProductSpace.Core ℝ R.lieAlgebra :=
    { inner := fun X Y => B (X : 𝔸) Y
      conj_inner_symm := fun X Y => involutionTraceForm_comm R.dagger Y X
      re_inner_nonneg := fun X => by
        by_cases hX : X = 0
        · subst X
          change 0 ≤ B 0 0
          simp
        · exact (hpos X hX).le
      add_left := fun X Y Z => by
        change B ((X : 𝔸) + Y) Z = B X Z + B Y Z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun X Y r => by
        change B (r • (X : 𝔸)) Y = r * B X Y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun X hX => by
        by_contra h
        exact (hpos X h).ne' hX }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  have hN : 0 < Module.finrank ℝ R.lieAlgebra := Module.finrank_pos_iff_exists_ne_zero.2 ⟨X, hX⟩
  have : NeZero (Module.finrank ℝ R.lieAlgebra) := ⟨hN.ne'⟩
  let f : Fin (Module.finrank ℝ R.lieAlgebra) → R.lieAlgebra := fun _ => X
  let Yo := gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) f
  have h0 : gramSchmidtNormed ℝ f 0 = ‖X‖⁻¹ • X := by
    have hg : gramSchmidt ℝ f 0 = X := by
      rw [gramSchmidt_def]
      have : Finset.Iio (0 : Fin (Module.finrank ℝ R.lieAlgebra)) = ∅ :=
        Finset.Iio_eq_empty.mpr (fun b _ => Fin.zero_le b)
      rw [this, Finset.sum_empty, sub_zero]
    rw [gramSchmidtNormed, hg]
    rfl
  have hne : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
  refine ⟨_, Yo.toBasis, 0, ‖X‖, fun a b => ?_, ?_⟩
  · have h := (orthonormal_iff_ite.mp Yo.orthonormal) a b
    rw [OrthonormalBasis.coe_toBasis]
    exact h
  · rw [OrthonormalBasis.coe_toBasis, gramSchmidtOrthonormalBasis_apply _ (by
      rw [h0]
      exact smul_ne_zero (inv_ne_zero hne) hX), h0, smul_smul, mul_inv_cancel₀ hne, one_smul]

variable {R}

/-- The coercion of a linear combination of elements of `𝔤` to `𝔸`. -/
theorem coe_sum_smul {N : ℕ} (c : Fin N → ℝ) (Y : Fin N → R.lieAlgebra) :
    ((∑ i, c i • Y i : R.lieAlgebra) : 𝔸) = ∑ i, c i • (Y i : 𝔸) := by
  change R.lieAlgebra.toSubmodule.subtype (∑ i, c i • Y i) = _
  simp only [map_sum, map_smul, Submodule.subtype_apply]

/-- Coordinates in a basis orthonormal for the trace form are inner products. -/
theorem repr_eq_lieTraceForm {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) (x : R.lieAlgebra)
    (a : Fin N) : Y.repr x a = R.lieTraceForm (Y a) x := by
  have hY' : ∀ a b, involutionTraceForm R.dagger (Y a : 𝔸) (Y b : 𝔸) =
      if a = b then 1 else 0 := hY
  conv_rhs => rw [← Y.sum_repr x]
  simp only [lieTraceForm]
  rw [coe_sum_smul, map_sum]
  simp only [map_smul, smul_eq_mul, hY', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **Parseval's identity** for the trace form. -/
theorem sum_lieTraceForm_mul {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) (x y : R.lieAlgebra) :
    ∑ a, R.lieTraceForm x (Y a) * R.lieTraceForm y (Y a) = R.lieTraceForm x y := by
  conv_rhs => rw [← Y.sum_repr y]
  conv_rhs => simp only [lieTraceForm]; rw [coe_sum_smul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, repr_eq_lieTraceForm hY]
  simp only [lieTraceForm]
  rw [involutionTraceForm_comm R.dagger (Y a : 𝔸) (y : 𝔸)]
  ring

/-- The trace form is invariant under `Ad(k)` for `k ∈ K`, as `dagger k = k⁻¹`. -/
theorem lieTraceForm_maximalCompactAdjoint (k : R.maximalCompact) (x y : R.lieAlgebra) :
    R.lieTraceForm (R.maximalCompactAdjoint k x) (R.maximalCompactAdjoint k y) =
      R.lieTraceForm x y := by
  simp only [lieTraceForm, coe_maximalCompactAdjoint]
  have hk := (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).1 k.2
  set u : 𝔸ˣ := R.toUnits k
  have hk' : R.dagger ((u⁻¹ : 𝔸ˣ) : 𝔸) = (u : 𝔸) := by
    have h1 : R.dagger (u : 𝔸) = ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
      rw [← mul_one (R.dagger (u : 𝔸)), ← Units.mul_inv u, ← mul_assoc, hk, one_mul]
    rw [← h1, R.dagger.apply_apply]
  rw [mul_assoc, involutionTraceForm_mul_left, ← mul_assoc (R.dagger (u : 𝔸)), ← mul_assoc,
    hk, one_mul, involutionTraceForm_mul_right, hk', mul_assoc, Units.inv_mul, mul_one]

/-- For a basis `Y` of `𝔤` orthonormal for `lieTraceForm` and `k ∈ K`, the real matrix `o` of
`Ad(k)` in `Y`, `o b a = ⟨Y b, Ad(k) Y a⟩`, satisfies `o oᵀ = 1`. -/
theorem sum_lieTraceForm_maximalCompactAdjoint {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) (k : R.maximalCompact)
    (b c : Fin N) :
    ∑ a, R.lieTraceForm (Y b) (R.maximalCompactAdjoint k (Y a)) *
        R.lieTraceForm (Y c) (R.maximalCompactAdjoint k (Y a)) = if b = c then 1 else 0 := by
  have h : ∀ z w : R.lieAlgebra, R.lieTraceForm z (R.maximalCompactAdjoint k w) =
      R.lieTraceForm (R.maximalCompactAdjoint k⁻¹ z) w := fun z w => by
    rw [← lieTraceForm_maximalCompactAdjoint k⁻¹ z, ← LinearEquiv.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, LinearEquiv.coe_one, id_eq]
  simp only [h]
  rw [sum_lieTraceForm_mul hY, lieTraceForm_maximalCompactAdjoint, hY]

variable (R)

/-- `1 ⊗ (r • y) = r • (1 ⊗ y)` in `𝔤_ℂ = ℂ ⊗ 𝔤`. -/
theorem one_tmul_smul (r : ℝ) (y : R.lieAlgebra) :
    (1 : ℂ) ⊗ₜ[ℝ] (r • y) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  congr 1

variable {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- The sum of squares `Δ = ∑ₐ dπ(Yₐ)²` along a family `Y` of vectors of `𝔤`. -/
def laplacian (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) {N : ℕ}
    (Y : Fin N → R.lieAlgebra) : Module.End ℂ V :=
  ∑ a, dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a) * dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a)

variable {R}

/-- Expansion of `dπ(1 ⊗ Ad(k) Yₐ)` in a basis `Y` of `𝔤` orthonormal for `lieTraceForm`. -/
theorem dπ_maximalCompactAdjoint_eq_sum (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) (k : R.maximalCompact)
    (a : Fin N) :
    dπ ((1 : ℂ) ⊗ₜ[ℝ] R.maximalCompactAdjoint k (Y a)) =
      ∑ b, ((R.lieTraceForm (Y b) (R.maximalCompactAdjoint k (Y a)) : ℝ) : ℂ) •
        dπ ((1 : ℂ) ⊗ₜ[ℝ] Y b) := by
  conv_lhs => rw [← Y.sum_repr (R.maximalCompactAdjoint k (Y a))]
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [one_tmul_smul, map_smul, repr_eq_lieTraceForm hY]

/-- **The Laplacian commutes with `K`.** If `ρ k (dπ X v) = dπ (Ad(k) X) (ρ k v)` for all `k`, `X`
and `v`, and `Y` is a basis of `𝔤` orthonormal for `lieTraceForm`, then `Δ = ∑ₐ dπ(1 ⊗ Yₐ)²`
commutes with every `ρ k`. -/
theorem laplacian_commute (ρ : Representation ℂ R.maximalCompact V)
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hK : ∀ (k : R.maximalCompact) (X : R.complexLieAlgebra) (v : V),
      ρ k (dπ X v) = dπ (R.pairAdjoint k X) (ρ k v))
    {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) (k : R.maximalCompact)
    (v : V) : ρ k (R.laplacian dπ Y v) = R.laplacian dπ Y (ρ k v) := by
  let D : Fin N → Module.End ℂ V := fun a => dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a)
  let o : Fin N → Fin N → ℂ := fun b a =>
    ((R.lieTraceForm (Y b) (R.maximalCompactAdjoint k (Y a)) : ℝ) : ℂ)
  have hD : ∀ a, ρ k * D a = (∑ b, o b a • D b) * ρ k := fun a => by
    rw [← dπ_maximalCompactAdjoint_eq_sum dπ hY k a]
    ext x
    rw [Module.End.mul_apply, Module.End.mul_apply, hK, pairAdjoint_tmul]
  have ho : ∀ b c, ∑ a, o b a * o c a = if b = c then 1 else 0 := fun b c => by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (sum_lieTraceForm_maximalCompactAdjoint hY k b c)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
    simp only [o]
    rw [h]
    split_ifs <;> simp
  have hmain : ρ k * R.laplacian dπ Y = R.laplacian dπ Y * ρ k := by
    have h1 : R.laplacian dπ Y = ∑ a, D a * D a := rfl
    rw [h1, Finset.mul_sum, Finset.sum_mul]
    calc ∑ a, ρ k * (D a * D a)
        = ∑ a, (∑ b, o b a • D b) * (∑ c, o c a • D c) * ρ k := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, hD, mul_assoc, hD, ← mul_assoc]
      _ = ∑ a, D a * D a * ρ k := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, sum_mul_self_orthogonal D o ho]
  exact LinearMap.congr_fun hmain v

end RealReductiveGroup

/-- **A finite-dimensional `K`-type argument.** Let `ρ` be a representation of a topological
group `K` on a complex vector space `V` such that `k ↦ ℓ (ρ k v)` is continuous for every
`v : V` and every complex-linear functional `ℓ : V →ₗ[ℂ] ℂ`, and such that for every continuous
matrix representation `τ : K →* Matrix (Fin d) (Fin d) ℂ` the space of intertwiners
`gkIntertwiners ρ d τ` is finite-dimensional. If the linear endomorphism `Δ` commutes with every
`ρ k`, then every `K`-finite vector `u` is annihilated by a nonzero polynomial in `Δ`: there are
`m` and coefficients `c` with `c m ≠ 0` and `∑_{j ≤ m} c j • Δ ^ j u = 0`. -/
theorem exists_poly_annihilating_of_commute {K : Type*} [Group K] [TopologicalSpace K]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
    (hcont : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (hfin : ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      FiniteDimensional ℂ (Langlands.Archimedean.gkIntertwiners ρ d τ))
    (Δ : Module.End ℂ V) (hΔ : ∀ k v, ρ k (Δ v) = Δ (ρ k v)) {u : V}
    (hu : FiniteVectors.IsFiniteVector ρ u) :
    ∃ (m : ℕ) (c : ℕ → ℂ), c m ≠ 0 ∧ ∑ j ∈ Finset.range (m + 1), c j • (Δ ^ j) u = 0 := by
  classical
  set F := FiniteVectors.orbitSpan ρ u with hF
  have : FiniteDimensional ℂ F := hu
  have hFρ : ∀ k, ∀ x ∈ F, ρ k x ∈ F := by
    intro k x hx
    have hle : F.map (ρ k) ≤ F := by
      rw [hF, FiniteVectors.orbitSpan, Submodule.map_span_le]
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨k * h, by simp [map_mul]⟩
    exact hle (Submodule.mem_map_of_mem hx)
  have hu0 : u ∈ F := Submodule.subset_span ⟨1, by simp⟩
  let σ : K →* (F →ₗ[ℂ] F) :=
    { toFun := fun k => (ρ k).restrict (hFρ k)
      map_one' := by
        ext x
        simp
      map_mul' := fun k h => by
        ext x
        simp [map_mul] }
  let b := Module.finBasis ℂ F
  let d := Module.finrank ℂ F
  let τ : K →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun k => LinearMap.toMatrix b b (σ k)
      map_one' := by
        rw [map_one]
        exact LinearMap.toMatrix_one b
      map_mul' := fun k h => by
        rw [map_mul]
        exact LinearMap.toMatrix_mul b _ _ }
  have hτ : Continuous τ := by
    refine continuous_matrix fun i j => ?_
    show Continuous fun k => LinearMap.toMatrix b b (σ k) i j
    simp only [LinearMap.toMatrix_apply]
    obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend (b.coord i)
    refine (hcont (b j : V) ℓ).congr fun k => ?_
    change ℓ (F.subtype (σ k (b j))) = _
    rw [← LinearMap.comp_apply, hℓ, Module.Basis.coord_apply]
  let T₀ : (Fin d → ℂ) →ₗ[ℂ] V := F.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hT₀ : T₀ ∈ Langlands.Archimedean.gkIntertwiners ρ d τ := by
    show ∀ k x, T₀ (τ k *ᵥ x) = ρ k (T₀ x)
    intro k x
    have h0 : ⇑(b.repr (b.equivFun.symm x)) = x := b.equivFun.apply_symm_apply x
    have h1 : τ k *ᵥ x = b.equivFun (σ k (b.equivFun.symm x)) := by
      show LinearMap.toMatrix b b (σ k) *ᵥ x = _
      rw [← h0, LinearMap.toMatrix_mulVec_repr, h0]
      rfl
    show ((b.equivFun.symm (τ k *ᵥ x) : F) : V) = ρ k ((b.equivFun.symm x : F) : V)
    rw [h1, LinearEquiv.symm_apply_apply]
    rfl
  let 𝓜 := Langlands.Archimedean.gkIntertwiners ρ d τ
  have : FiniteDimensional ℂ 𝓜 := hfin d τ hτ
  have hmem : ∀ S ∈ 𝓜, LinearMap.llcomp ℂ (Fin d → ℂ) V V Δ S ∈ 𝓜 := by
    intro S hS
    have hS' : ∀ k x, S (τ k *ᵥ x) = ρ k (S x) := hS
    show ∀ k x, Δ (S (τ k *ᵥ x)) = ρ k (Δ (S x))
    intro k x
    rw [hS', hΔ]
  let Φ : Module.End ℂ 𝓜 := (LinearMap.llcomp ℂ (Fin d → ℂ) V V Δ).restrict hmem
  have hpow : ∀ (i : ℕ) (S : 𝓜), (((Φ ^ i) S : 𝓜) : (Fin d → ℂ) →ₗ[ℂ] V) =
      (Δ ^ i) ∘ₗ (S : (Fin d → ℂ) →ₗ[ℂ] V) := by
    intro i
    induction i with
    | zero =>
      intro S
      ext x
      simp
    | succ i ih =>
      intro S
      rw [pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply, ih, pow_succ',
        Module.End.mul_eq_comp, LinearMap.comp_assoc]
      rfl
  set p := Φ.charpoly
  have hzero : (Polynomial.aeval Φ p) ⟨T₀, hT₀⟩ = 0 := by
    rw [LinearMap.aeval_self_charpoly]
    rfl
  rw [Polynomial.aeval_eq_sum_range] at hzero
  refine ⟨p.natDegree, p.coeff, ?_, ?_⟩
  · rw [Polynomial.coeff_natDegree, (LinearMap.charpoly_monic Φ).leadingCoeff]
    exact one_ne_zero
  · have h := congrArg (fun S : 𝓜 => (S : (Fin d → ℂ) →ₗ[ℂ] V) (b.equivFun ⟨u, hu0⟩)) hzero
    simp only [LinearMap.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul, LinearMap.sum_apply, hpow, LinearMap.comp_apply,
      ZeroMemClass.coe_zero, LinearMap.zero_apply] at h
    have hT : T₀ (b.equivFun ⟨u, hu0⟩) = u := by
      show ((b.equivFun.symm (b.equivFun ⟨u, hu0⟩) : F) : V) = u
      rw [LinearEquiv.symm_apply_apply]
    simpa only [hT] using h

section HarishChandra

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G)

/-- For an admissible `π` and a representation `ρ` of `K` on the Harish-Chandra space with `ρ k x =
π(k) x`, the `K`-intertwiners from a continuous matrix representation `τ` of `K` into `ρ` form a
finite-dimensional space. -/
theorem finiteDimensional_gkIntertwiners (hadm : IsAdmissibleLC π.action R.maximalCompact)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    (hρ : ∀ (k : R.maximalCompact) (x : harishChandraSpace R π),
      (ρ k x : π.Space) = π.action (k : G) x)
    (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) :
    FiniteDimensional ℂ (Langlands.Archimedean.gkIntertwiners ρ d τ) := by
  have := finiteDimensional_intertwinersOf R π hadm d τ hτ
  let H := harishChandraSpace R π
  let f : Langlands.Archimedean.gkIntertwiners ρ d τ →ₗ[ℂ]
      intertwinersOf (π.action.comp R.maximalCompact.subtype) d τ :=
    ((LinearMap.llcomp ℂ (Fin d → ℂ) H π.Space H.subtype).comp
      (Langlands.Archimedean.gkIntertwiners ρ d τ).subtype).codRestrict
        (intertwinersOf (π.action.comp R.maximalCompact.subtype) d τ) (fun S => by
        have hS : ∀ k x, (S : (Fin d → ℂ) →ₗ[ℂ] H) (τ k *ᵥ x) =
            ρ k ((S : (Fin d → ℂ) →ₗ[ℂ] H) x) := S.2
        show ∀ k x, ((S : (Fin d → ℂ) →ₗ[ℂ] H) (τ k *ᵥ x) : π.Space) =
          π.action (k : G) ((S : (Fin d → ℂ) →ₗ[ℂ] H) x)
        intro k x
        rw [hS, hρ])
  refine FiniteDimensional.of_injective f fun S T hST =>
    Subtype.ext (LinearMap.ext fun x => Subtype.ext ?_)
  exact congrArg (fun S : intertwinersOf (π.action.comp R.maximalCompact.subtype) d τ =>
    (S : (Fin d → ℂ) →ₗ[ℂ] π.Space) x) hST

/-- **Every vector of the Harish-Chandra module of an admissible representation is annihilated by a
nonzero polynomial in the Laplacian.** Let `π` be admissible, `(ρ, dπ)` a Harish-Chandra module
structure on its Harish-Chandra space (the smooth `K`-finite vectors), and `Y` a basis of `𝔤`
orthonormal for `lieTraceForm`. Then every `u` satisfies `∑_{j ≤ m} c j • Δ ^ j u = 0` for some `m`
and coefficients `c` with `c m ≠ 0`, where `Δ = ∑ₐ dπ(1 ⊗ Yₐ)²`. -/
theorem exists_poly_laplacian (hadm : IsAdmissibleLC π.action R.maximalCompact)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (hHC : IsHarishChandraModuleOf R π ρ dπ) {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0)
    (u : harishChandraSpace R π) :
    ∃ (m : ℕ) (c : ℕ → ℂ), c m ≠ 0 ∧
      ∑ j ∈ Finset.range (m + 1), c j • (R.laplacian dπ Y ^ j) u = 0 :=
  exists_poly_annihilating_of_commute ρ hHC.2.2.2.1
    (fun d τ hτ => finiteDimensional_gkIntertwiners R π hadm hHC.1 d τ hτ)
    (R.laplacian dπ Y)
    (fun k v => RealReductiveGroup.laplacian_commute ρ dπ hHC.2.2.2.2.2 hY k v)
    (hHC.2.2.1 u)

end HarishChandra

end Langlands.RealReductive
