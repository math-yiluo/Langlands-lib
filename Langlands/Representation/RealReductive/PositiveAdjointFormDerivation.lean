import Langlands.Representation.RealReductive.LieAlgebraCentralRadical
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Derivations and eigenbases for a Lie algebra with a positive adjoint form

Let `𝔤` be a finite-dimensional real Lie algebra with a positive adjoint form
(`Langlands.Algebra.IsPositiveAdjointForm B θ`: `B` positive definite and symmetric, `θ`
involutive, `B ⁅x, y⁆ z = B y ⁅θ x, z⁆`). This module proves:

* `exists_orthonormal_basis`: `𝔤` has a `B`-orthonormal basis;
* `eq_zero_of_trace_mul_eq_zero`: if `S` is the `B`-adjoint of `T` and `trace (T S) = 0`, then
  `T = 0` (in an orthonormal basis `u`, `trace (T S) = ∑ B (S uᵢ) (S uᵢ)`);
* `mem_center_of_killing`: an element `x` with `trace (ad x ∘ ad z) = 0` for all `z` is central;
* `lie_eq_zero_of_mem_center`: a bracket `⁅y, X⁆` that is central is zero;
* `exists_eq_ad_of_derivation`: every derivation of `𝔤` vanishing on the centre is inner;
* `exists_eigenbasis`: for `X` with `θ X = X`, `ad X` has a basis of eigenvectors with real
  eigenvalues (`ad X` is `B`-symmetric; spectral theorem in Euclidean space).

The derivation statement is the reductive form of the theorem that the derivations of a
semisimple Lie algebra are inner (Humphreys 1972, §5.3, Theorem, printed p. 23). The proof follows the argument with the Killing form
`κ (x, y) = trace (ad x ∘ ad y)`: its radical is the centre, so `κ` is nondegenerate on the
`B`-orthogonal complement `𝔰` of the centre, and there is `y ∈ 𝔰` with
`κ (y, x) = trace (D ∘ ad x)` for `x ∈ 𝔰`. For `D' = D - ad y`, `κ (D' x, z) =
trace (D' ∘ ad ⁅x, z⁆) = 0`, so `D'` takes central values, kills brackets and the centre, and
vanishes.
-/

noncomputable section

set_option autoImplicit false

open Module LieAlgebra

namespace Langlands.Algebra.IsPositiveAdjointForm

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {B : LinearMap.BilinForm ℝ 𝔤} {θ : 𝔤 → 𝔤} (h : IsPositiveAdjointForm B θ)
include h

/-! ## Orthonormal bases and traces -/

/-- `𝔤` has a `B`-orthonormal basis. -/
theorem exists_orthonormal_basis :
    ∃ u : Basis (Fin (finrank ℝ 𝔤)) ℝ 𝔤, ∀ i j, B (u i) (u j) = if i = j then 1 else 0 := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨h.symm⟩
  have hpos : ∀ i, 0 < B (v i) (v i) := fun i => h.pos _ (v.ne_zero i)
  let c : Fin (finrank ℝ 𝔤) → ℝˣ := fun i =>
    Units.mk0 (Real.sqrt (B (v i) (v i)))⁻¹ (inv_ne_zero (Real.sqrt_pos.mpr (hpos i)).ne')
  refine ⟨v.unitsSMul c, fun i j => ?_⟩
  simp only [Basis.unitsSMul_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  split_ifs with hij
  · subst hij
    simp only [c, Units.val_mk0]
    field_simp
    rw [Real.sq_sqrt (hpos i).le, div_self (hpos i).ne']
  · rw [hv hij, mul_zero, mul_zero]

omit h [FiniteDimensional ℝ 𝔤] in
/-- In a `B`-orthonormal basis, the coordinates are given by `B`. -/
theorem repr_eq_of_orthonormal {u : Basis (Fin (finrank ℝ 𝔤)) ℝ 𝔤}
    (hu : ∀ i j, B (u i) (u j) = if i = j then 1 else 0) (x : 𝔤) (i : Fin (finrank ℝ 𝔤)) :
    u.repr x i = B x (u i) := by
  conv_rhs => rw [← u.sum_repr x]
  rw [map_sum, LinearMap.sum_apply]
  simp only [LinearMap.map_smul₂, smul_eq_mul, hu, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]

omit h [FiniteDimensional ℝ 𝔤] in
/-- In a `B`-orthonormal basis, `trace F = ∑ B (F uᵢ) uᵢ`. -/
theorem trace_eq_sum_of_orthonormal {u : Basis (Fin (finrank ℝ 𝔤)) ℝ 𝔤}
    (hu : ∀ i j, B (u i) (u j) = if i = j then 1 else 0) (F : Module.End ℝ 𝔤) :
    LinearMap.trace ℝ 𝔤 F = ∑ i, B (F (u i)) (u i) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ u, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, repr_eq_of_orthonormal hu]

/-- If `S` is the `B`-adjoint of `T` and `trace (T S) = 0`, then `T = 0`. -/
theorem eq_zero_of_trace_mul_eq_zero {T S : Module.End ℝ 𝔤} (hTS : ∀ a c, B (T a) c = B a (S c))
    (htr : LinearMap.trace ℝ 𝔤 (T * S) = 0) : T = 0 := by
  obtain ⟨u, hu⟩ := h.exists_orthonormal_basis
  rw [trace_eq_sum_of_orthonormal hu] at htr
  have hterm : ∀ i, B ((T * S) (u i)) (u i) = B (S (u i)) (S (u i)) := fun i => by
    rw [Module.End.mul_apply, hTS]
  simp only [hterm] at htr
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ B (S (u i)) (S (u i)) := fun i _ => by
    by_cases hz : S (u i) = 0
    · simp [hz]
    · exact (h.pos _ hz).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htr
  have hS : S = 0 := u.ext fun i => by
    by_contra hne
    exact (h.pos _ hne).ne' (hzero i (Finset.mem_univ i))
  apply LinearMap.ext
  intro a
  by_contra hne
  have := h.pos _ hne
  rw [hTS, hS, LinearMap.zero_apply, map_zero] at this
  exact lt_irrefl 0 this

/-! ## The Killing form and the centre -/

omit h in
/-- The Killing form `κ (x, y) = trace (ad x ∘ ad y)`. -/
abbrev killing (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] : LinearMap.BilinForm ℝ 𝔤 :=
  ((LinearMap.mul ℝ (Module.End ℝ 𝔤)).compl₁₂ (ad ℝ 𝔤 : 𝔤 →ₗ[ℝ] Module.End ℝ 𝔤)
    (ad ℝ 𝔤 : 𝔤 →ₗ[ℝ] Module.End ℝ 𝔤)).compr₂ (LinearMap.trace ℝ 𝔤)

omit h [FiniteDimensional ℝ 𝔤] in
theorem killing_apply (x y : 𝔤) :
    killing 𝔤 x y = LinearMap.trace ℝ 𝔤 (ad ℝ 𝔤 x * ad ℝ 𝔤 y) := by
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap,
    LinearMap.mul_apply']

/-- An element `x` with `κ (x, z) = 0` for all `z` is central. -/
theorem mem_center_of_killing {x : 𝔤} (hx : ∀ z, killing 𝔤 x z = 0) : x ∈ center ℝ 𝔤 := by
  have hT : ad ℝ 𝔤 x = 0 := by
    refine h.eq_zero_of_trace_mul_eq_zero (S := ad ℝ 𝔤 (θ x)) (fun a c => ?_) ?_
    · simp only [ad_apply]; exact h.lie x a c
    · rw [← killing_apply]; exact hx _
  rw [LieModule.mem_maxTrivSubmodule]
  intro v
  rw [← lie_skew, ← ad_apply ℝ, hT, LinearMap.zero_apply, neg_zero]

omit [FiniteDimensional ℝ 𝔤] in
/-- A central bracket `⁅y, X⁆` vanishes. -/
theorem lie_eq_zero_of_mem_center {y X : 𝔤} (hc : ⁅y, X⁆ ∈ center ℝ 𝔤) : ⁅y, X⁆ = 0 := by
  by_contra hne
  have hpos := h.pos _ hne
  rw [h.lie, (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 _).mp hc (θ y), map_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ## Derivations vanishing on the centre are inner -/

/-- **Derivations vanishing on the centre are inner.** -/
theorem exists_eq_ad_of_derivation (D : Module.End ℝ 𝔤)
    (hD : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) (hc : ∀ z ∈ center ℝ 𝔤, D z = 0) :
    ∃ y : 𝔤, ∀ x, D x = ⁅y, x⁆ := by
  set Z : Submodule ℝ 𝔤 := (center ℝ 𝔤 : Submodule ℝ 𝔤)
  set s : Submodule ℝ 𝔤 := B.orthogonal Z
  have hrefl : B.IsRefl := fun x y hxy => by rw [h.symm]; exact hxy
  have hdisj : Disjoint Z s := by
    rw [Submodule.disjoint_def]
    intro x hxZ hxs
    by_contra hne
    exact (h.pos x hne).ne' (hxs x hxZ)
  have hcompl : IsCompl Z s :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hrefl).mpr hdisj
  have hsplit : ∀ v : 𝔤, ∃ z ∈ Z, ∃ t ∈ s, v = z + t := fun v => by
    have hv : v ∈ Z ⊔ s := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨z, hz, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨z, hz, t, ht, rfl⟩
  have had_center : ∀ z ∈ Z, ad ℝ 𝔤 z = 0 := fun z hz => by
    apply LinearMap.ext
    intro v
    rw [ad_apply, LinearMap.zero_apply, ← lie_skew,
      (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 z).mp hz, neg_zero]
  -- the Riesz map of the Killing form on `s` is bijective
  let Φ : s →ₗ[ℝ] Module.Dual ℝ s :=
    ((killing 𝔤).compl₁₂ s.subtype s.subtype)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have hy' : ∀ v : 𝔤, killing 𝔤 y v = 0 := fun v => by
      obtain ⟨z, hz, t, ht, rfl⟩ := hsplit v
      rw [map_add, killing_apply, had_center z hz, mul_zero, map_zero, zero_add]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hy) ⟨t, ht⟩
    have hyZ := h.mem_center_of_killing hy'
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj _ hyZ y.2)
  have hΦs : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hΦ
  let f : Module.Dual ℝ s :=
    (LinearMap.trace ℝ 𝔤).comp ((LinearMap.mul ℝ (Module.End ℝ 𝔤) D).comp
      ((ad ℝ 𝔤 : 𝔤 →ₗ[ℝ] Module.End ℝ 𝔤).comp s.subtype))
  obtain ⟨y, hy⟩ := hΦs f
  -- `D' = D - ad y`
  obtain ⟨D', hD'def⟩ : ∃ D' : Module.End ℝ 𝔤, D' = D - ad ℝ 𝔤 (y : 𝔤) := ⟨_, rfl⟩
  have hD' : ∀ a b, D' ⁅a, b⁆ = ⁅D' a, b⁆ + ⁅a, D' b⁆ := fun a b => by
    rw [hD'def, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, ad_apply, ad_apply,
      ad_apply, hD, leibniz_lie, sub_lie, lie_sub]
    abel
  have htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (D' * ad ℝ 𝔤 x) = 0 := fun x => by
    obtain ⟨z, hz, t, ht, rfl⟩ := hsplit x
    rw [map_add, had_center z hz, zero_add, hD'def, sub_mul, map_sub, sub_eq_zero]
    have := LinearMap.congr_fun hy ⟨t, ht⟩
    simp only [Φ, f, LinearMap.compl₁₂_apply, Submodule.subtype_apply, LinearMap.comp_apply,
      LinearMap.mul_apply', killing_apply] at this
    exact this.symm
  have hadD' : ∀ x : 𝔤, ad ℝ 𝔤 (D' x) = D' * ad ℝ 𝔤 x - ad ℝ 𝔤 x * D' := fun x => by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ad_apply, ad_apply,
      ad_apply, hD']
    abel
  have hcen : ∀ x : 𝔤, D' x ∈ center ℝ 𝔤 := fun x => by
    refine h.mem_center_of_killing fun z => ?_
    have hbr : ad ℝ 𝔤 x * ad ℝ 𝔤 z - ad ℝ 𝔤 z * ad ℝ 𝔤 x = ad ℝ 𝔤 ⁅x, z⁆ := by
      apply LinearMap.ext
      intro v
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ad_apply, ad_apply,
        ad_apply, ad_apply, ad_apply, leibniz_lie]
      abel
    rw [killing_apply, hadD', sub_mul, mul_assoc, mul_assoc, map_sub,
      LinearMap.trace_mul_comm ℝ (ad ℝ 𝔤 x) (D' * ad ℝ 𝔤 z), mul_assoc, ← map_sub, ← mul_sub,
      hbr]
    exact htr _
  have hkill_center : ∀ z ∈ Z, D' z = 0 := fun z hz => by
    rw [hD'def, LinearMap.sub_apply, hc z hz, ad_apply,
      (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 z).mp hz, sub_zero]
  have hkill_bracket : ∀ a b : 𝔤, D' ⁅a, b⁆ = 0 := fun a b => by
    rw [hD', (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 _).mp (hcen b) a, ← lie_skew,
      (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 _).mp (hcen a) b, neg_zero, add_zero]
  have hderived : (⁅(⊤ : LieIdeal ℝ 𝔤), ⊤⁆ : LieIdeal ℝ 𝔤).toSubmodule ≤ LinearMap.ker D' := by
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
    rintro _ ⟨a, c, rfl⟩
    exact hkill_bracket _ _
  refine ⟨y, fun x => ?_⟩
  obtain ⟨c, hc', d, hd, rfl⟩ := h.exists_add_mem_center_mem_derived x
  have h1 : D' (c + d) = 0 := by
    rw [map_add, hkill_center c hc', zero_add]
    exact hderived ((LieSubmodule.mem_toSubmodule _).mpr hd)
  rw [hD'def, LinearMap.sub_apply, sub_eq_zero] at h1
  rw [h1, ad_apply]

/-! ## Eigenbases of `ad X` for `θ`-fixed `X` -/

/-- For `X` with `θ X = X`, `ad X` has a basis of eigenvectors with real eigenvalues. -/
theorem exists_eigenbasis {X : 𝔤} (hX : θ X = X) :
    ∃ (v : Basis (Fin (finrank ℝ 𝔤)) ℝ 𝔤) (μ : Fin (finrank ℝ 𝔤) → ℝ),
      ∀ i, ⁅X, v i⁆ = μ i • v i := by
  obtain ⟨u, hu⟩ := h.exists_orthonormal_basis
  let e : 𝔤 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ 𝔤)) :=
    u.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ 𝔤) → ℝ)).symm
  have he1 : ∀ (x : 𝔤) (i : Fin (finrank ℝ 𝔤)), (e x) i = u.repr x i := fun _ _ => rfl
  have he : ∀ a c, B a c = inner ℝ (e a) (e c) := fun a c => by
    rw [PiLp.inner_apply]
    conv_lhs => rw [← u.sum_repr a]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul₂, smul_eq_mul, h.symm, ← repr_eq_of_orthonormal hu, he1, he1,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
  let T : EuclideanSpace ℝ (Fin (finrank ℝ 𝔤)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ 𝔤)) :=
    (e : 𝔤 →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ 𝔤))).comp
      ((ad ℝ 𝔤 X : 𝔤 →ₗ[ℝ] 𝔤).comp (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ 𝔤)) →ₗ[ℝ] 𝔤))
  have hT : T.IsSymmetric := fun a c => by
    have := h.lie X (e.symm a) (e.symm c)
    rw [hX, he, he, e.apply_symm_apply, e.apply_symm_apply] at this
    exact this
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ 𝔤))) = finrank ℝ 𝔤 :=
    finrank_euclideanSpace_fin
  refine ⟨(hT.eigenvectorBasis hn).toBasis.map e.symm, hT.eigenvalues hn, fun i => ?_⟩
  rw [Basis.map_apply, OrthonormalBasis.coe_toBasis]
  have := hT.apply_eigenvectorBasis hn i
  have hTe : ∀ a, T a = e ⁅X, e.symm a⁆ := fun _ => rfl
  rw [hTe] at this
  rw [← e.symm_apply_apply ⁅X, e.symm _⁆, this, map_smul]
  rfl

end Langlands.Algebra.IsPositiveAdjointForm
