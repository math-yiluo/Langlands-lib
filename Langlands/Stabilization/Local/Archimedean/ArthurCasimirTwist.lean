import Langlands.Stabilization.Local.Archimedean.ArthurCasimirCodimOne

/-! # The inverse of `σ - 1` on the root subspace -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra

namespace Langlands.Stabilization.Local.Archimedean.ArthurCasimir

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- `𝔮` is stable under `ad 𝔥`. -/
theorem lie_mem_rootSubmodule [FiniteDimensional ℂ L] (hC : IsSplitCartan H) {h x : L}
    (hh : h ∈ H) (hx : x ∈ rootSubmodule H) : ⁅h, x⁆ ∈ rootSubmodule H := by
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  rw [rootSubmodule_eq_span W] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    have h1 : ⁅h, W.b j⁆ = W.w j ⟨h, hh⟩ • W.b j := (mem_weightSpace _ _).mp (W.mem j) ⟨h, hh⟩
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  | zero => rw [lie_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [lie_add]; exact add_mem hy hz
  | smul c y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ c hy

section Inverse

variable [FiniteDimensional ℂ L] (σ : L →ₗ[ℂ] L)
  (hq : ∀ x ∈ rootSubmodule H, σ x ∈ rootSubmodule H)

/-- `1 - σ` on `𝔮`. -/
def oneSubRestrict : rootSubmodule H →ₗ[ℂ] rootSubmodule H :=
  (LinearMap.id - σ).restrict (p := rootSubmodule H) (q := rootSubmodule H)
    (fun x hx => (rootSubmodule H).sub_mem hx (hq x hx))

omit [FiniteDimensional ℂ L] in
theorem starDiscriminant_eq :
    starDiscriminant H σ = LinearMap.det (oneSubRestrict σ hq) := by
  unfold starDiscriminant
  split_ifs
  rfl

variable (hdet : starDiscriminant H σ ≠ 0)

/-- `1 - σ` on `𝔮` as a linear equivalence, when `D_⋆(σ) ≠ 0`. -/
def oneSubEquiv : rootSubmodule H ≃ₗ[ℂ] rootSubmodule H :=
  LinearMap.equivOfDetNeZero (oneSubRestrict σ hq) (by rwa [← starDiscriminant_eq σ hq])

theorem oneSubEquiv_apply (y : rootSubmodule H) :
    ((oneSubEquiv σ hq hdet y : rootSubmodule H) : L) = y - σ y := rfl

/-- `Φ = (σ - 1)⁻¹` on `𝔮`. -/
def twistInverse : rootSubmodule H →ₗ[ℂ] rootSubmodule H :=
  -((oneSubEquiv σ hq hdet).symm : rootSubmodule H →ₗ[ℂ] rootSubmodule H)

theorem twistInverse_apply (x : rootSubmodule H) :
    ((twistInverse σ hq hdet x : rootSubmodule H) : L) =
      -(((oneSubEquiv σ hq hdet).symm x : rootSubmodule H) : L) := rfl

/-- `σ (Φ x) - Φ x = x`. -/
theorem twistInverse_spec (x : rootSubmodule H) :
    σ (twistInverse σ hq hdet x : L) - twistInverse σ hq hdet x = x := by
  have h := oneSubEquiv_apply σ hq hdet ((oneSubEquiv σ hq hdet).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [twistInverse_apply, map_neg, h]
  abel

/-- `Φ` commutes with every linear map that preserves `𝔮` and commutes with `σ`. -/
theorem map_twistInverse (T : L →ₗ[ℂ] L) (hTq : ∀ x ∈ rootSubmodule H, T x ∈ rootSubmodule H)
    (hTσ : ∀ x, T (σ x) = σ (T x)) (x : rootSubmodule H) :
    T (twistInverse σ hq hdet x : L) = twistInverse σ hq hdet ⟨T x, hTq x x.2⟩ := by
  have h1 : (⟨T ((oneSubEquiv σ hq hdet).symm x : L), hTq _ ((oneSubEquiv σ hq hdet).symm x).2⟩ :
      rootSubmodule H) = (oneSubEquiv σ hq hdet).symm ⟨T x, hTq x x.2⟩ := by
    apply (oneSubEquiv σ hq hdet).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    have h2 := oneSubEquiv_apply σ hq hdet ((oneSubEquiv σ hq hdet).symm x)
    rw [LinearEquiv.apply_symm_apply] at h2
    rw [oneSubEquiv_apply]
    change T _ - σ (T _) = T x
    rw [← hTσ, ← map_sub, ← h2]
  rw [twistInverse_apply, twistInverse_apply, map_neg, ← h1]

/-- `Φ` preserves the weights of the elements of `𝔥` fixed by `σ`, for an automorphism `σ`. -/
theorem lie_twistInverse (hC : IsSplitCartan H) (hσ : ∀ x y : L, σ ⁅x, y⁆ = ⁅σ x, σ y⁆) {h : L}
    (hh : h ∈ H) (hσh : σ h = h) {c : ℂ} {x : rootSubmodule H} (hx : ⁅h, (x : L)⁆ = c • (x : L)) :
    ⁅h, (twistInverse σ hq hdet x : L)⁆ = c • (twistInverse σ hq hdet x : L) := by
  have h1 := map_twistInverse σ hq hdet (LieAlgebra.ad ℂ L h)
    (fun y hy => lie_mem_rootSubmodule hC hh hy)
    (fun y => by rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, hσ, hσh]) x
  rw [LieAlgebra.ad_apply] at h1
  rw [h1]
  have h2 : (⟨(LieAlgebra.ad ℂ L h) x, lie_mem_rootSubmodule hC hh x.2⟩ : rootSubmodule H) =
      c • x := Subtype.ext (by
        show ⁅h, (x : L)⁆ = ((c • x : rootSubmodule H) : L)
        rw [hx]
        rfl)
  rw [h2, map_smul]
  rfl

omit [FiniteDimensional ℂ L] in
include hq in
/-- The powers of `σ` preserve `𝔮`. -/
theorem pow_mem_rootSubmodule (k : ℕ) {x : L} (hx : x ∈ rootSubmodule H) :
    (σ ^ k) x ∈ rootSubmodule H := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hq _ ih

/-- Telescoping: `σᵏ (Φ x) - Φ x = ∑_{i < k} σⁱ x`. -/
theorem pow_twistInverse_sub (x : rootSubmodule H) (k : ℕ) :
    (σ ^ k) (twistInverse σ hq hdet x : L) - twistInverse σ hq hdet x =
      ∑ i ∈ Finset.range k, (σ ^ i) (x : L) := by
  have h : ∀ i, (σ ^ (i + 1)) (twistInverse σ hq hdet x : L) -
      (σ ^ i) (twistInverse σ hq hdet x : L) = (σ ^ i) (x : L) := by
    intro i
    rw [pow_succ, Module.End.mul_apply, ← map_sub, twistInverse_spec]
  rw [Finset.sum_congr rfl (fun i _ => (h i).symm),
    Finset.sum_range_sub (fun i => (σ ^ i) (twistInverse σ hq hdet x : L)) k, pow_zero,
    Module.End.one_apply]

/-- `Φ` preserves the eigenvectors of the powers of `σ` in `𝔮`. -/
theorem pow_twistInverse_eq_smul (k : ℕ) {c : ℂ} {x : rootSubmodule H}
    (hx : (σ ^ k) (x : L) = c • (x : L)) :
    (σ ^ k) (twistInverse σ hq hdet x : L) = c • (twistInverse σ hq hdet x : L) := by
  rw [map_twistInverse σ hq hdet (σ ^ k) (fun y hy => pow_mem_rootSubmodule σ hq k hy)
    (fun y => LinearMap.congr_fun (pow_mul_comm' σ k) y)]
  have h : (⟨(σ ^ k) (x : L), pow_mem_rootSubmodule σ hq k x.2⟩ : rootSubmodule H) = c • x :=
    Subtype.ext hx
  rw [h, map_smul]
  rfl

end Inverse

section Orbit

variable [FiniteDimensional ℂ L] (σ : L ≃ₗ⁅ℂ⁆ L) (hσH : ∀ h : L, h ∈ H → σ h ∈ H)
  (hC : IsSplitCartan H)

include hσH hC in
/-- `n_{-χ} = n_χ`. -/
theorem twistOrbitLength_neg {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥)
    (hχ' : weightSpace L (-χ) ≠ ⊥) :
    twistOrbitLength H σ.toLieHom.toLinearMap (-χ) =
      twistOrbitLength H σ.toLieHom.toLinearMap χ := by
  obtain ⟨hn0, hn, hmin⟩ := twistOrbitLength_spec σ hσH hC hχ
  obtain ⟨hn0', hn', hmin'⟩ := twistOrbitLength_spec σ hσH hC hχ'
  rcases lt_trichotomy (twistOrbitLength H σ.toLieHom.toLinearMap (-χ))
      (twistOrbitLength H σ.toLieHom.toLinearMap χ) with h | h | h
  · exfalso
    apply hmin _ hn0' h
    rw [iterate_twistWeight_neg] at hn'
    exact neg_inj.mp hn'
  · exact h
  · exfalso
    apply hmin' _ hn0 h
    rw [iterate_twistWeight_neg, hn]

include hσH hC in
/-- `B(Φ e, Φ d) = n_χ (1 - c_χ)⁻¹ (1 - c_χ⁻¹)⁻¹` for root vectors `e` of weight `χ` and `d` of
weight `-χ` with `B(e, d) = 1`, where `c_χ` is the scalar by which `σ^{n_χ}` acts on `𝔤_χ`. -/
theorem form_twistInverse
    (hq : ∀ x ∈ rootSubmodule H, σ.toLieHom.toLinearMap x ∈ rootSubmodule H)
    (hdet : starDiscriminant H σ.toLieHom.toLinearMap ≠ 0)
    (B : LinearMap.BilinForm ℂ L) (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hσB : ∀ x y : L, B (σ x) (σ y) = B x y) {χ : H → ℂ} (hχ0 : χ ≠ 0)
    {e d : rootSubmodule H} (he : (e : L) ∈ weightSpace L χ)
    (hd : (d : L) ∈ weightSpace L (-χ)) (hed : B e d = 1) :
    B (twistInverse σ.toLieHom.toLinearMap hq hdet e : L)
        (twistInverse σ.toLieHom.toLinearMap hq hdet d : L) =
      (twistOrbitLength H σ.toLieHom.toLinearMap χ : ℂ) *
        ((1 - twistRootValue H σ.toLieHom.toLinearMap χ)⁻¹ *
          (1 - (twistRootValue H σ.toLieHom.toLinearMap χ)⁻¹)⁻¹) := by
  have he0 : (e : L) ≠ 0 := by
    intro h
    rw [h, LinearMap.map_zero₂] at hed
    exact zero_ne_one hed
  have hd0 : (d : L) ≠ 0 := by
    intro h
    rw [h, map_zero] at hed
    exact zero_ne_one hed
  have hχ : weightSpace L χ ≠ ⊥ := weightSpace_ne_bot_of_mem he he0
  have hχ' : weightSpace L (-χ) ≠ ⊥ := weightSpace_ne_bot_of_mem hd hd0
  have hne : (σ.toLieHom.toLinearMap ^ twistOrbitLength H σ.toLieHom.toLinearMap χ) (e : L) =
      twistRootValue H σ.toLieHom.toLinearMap χ • (e : L) :=
    twistRootValue_spec σ hσH hC hχ0 hχ he
  have hnd : (σ.toLieHom.toLinearMap ^ twistOrbitLength H σ.toLieHom.toLinearMap χ) (d : L) =
      twistRootValue H σ.toLieHom.toLinearMap (-χ) • (d : L) := by
    have := twistRootValue_spec σ hσH hC (neg_ne_zero.mpr hχ0) hχ' hd
    rwa [twistOrbitLength_neg σ hσH hC hχ hχ'] at this
  have hcc : twistRootValue H σ.toLieHom.toLinearMap χ *
      twistRootValue H σ.toLieHom.toLinearMap (-χ) = 1 := by
    have := form_pow σ B hσB (twistOrbitLength H σ.toLieHom.toLinearMap χ) e d
    rw [hne, hnd, LinearMap.map_smul₂, map_smul, hed] at this
    simpa using this
  have hc' : twistRootValue H σ.toLieHom.toLinearMap (-χ) =
      (twistRootValue H σ.toLieHom.toLinearMap χ)⁻¹ := eq_inv_of_mul_eq_one_right hcc
  have hΦe : (twistRootValue H σ.toLieHom.toLinearMap χ - 1) •
      (twistInverse σ.toLieHom.toLinearMap hq hdet e : L) =
      ∑ k ∈ Finset.range (twistOrbitLength H σ.toLieHom.toLinearMap χ),
        (σ.toLieHom.toLinearMap ^ k) (e : L) := by
    rw [← pow_twistInverse_sub, pow_twistInverse_eq_smul _ hq hdet _ hne, sub_smul, one_smul]
  have hΦd : (twistRootValue H σ.toLieHom.toLinearMap (-χ) - 1) •
      (twistInverse σ.toLieHom.toLinearMap hq hdet d : L) =
      ∑ l ∈ Finset.range (twistOrbitLength H σ.toLieHom.toLinearMap χ),
        (σ.toLieHom.toLinearMap ^ l) (d : L) := by
    rw [← pow_twistInverse_sub, pow_twistInverse_eq_smul _ hq hdet _ hnd, sub_smul, one_smul]
  have key : B ((twistRootValue H σ.toLieHom.toLinearMap χ - 1) •
      (twistInverse σ.toLieHom.toLinearMap hq hdet e : L))
      ((twistRootValue H σ.toLieHom.toLinearMap (-χ) - 1) •
        (twistInverse σ.toLieHom.toLinearMap hq hdet d : L)) =
      (twistOrbitLength H σ.toLieHom.toLinearMap χ : ℂ) := by
    rw [hΦe, hΦd]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm, orbit_form_sum σ hσH hC B hInv hσB hχ he hd]
    rw [hed, nsmul_eq_mul, mul_one]
  rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, hc'] at key
  have hn0 : (twistOrbitLength H σ.toLieHom.toLinearMap χ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (twistOrbitLength_spec σ hσH hC hχ).1.ne'
  have h1 : 1 - twistRootValue H σ.toLieHom.toLinearMap χ ≠ 0 := by
    intro h
    apply hn0
    rw [← key, show twistRootValue H σ.toLieHom.toLinearMap χ - 1 =
      -(1 - twistRootValue H σ.toLieHom.toLinearMap χ) by ring, h]
    ring
  have h2 : 1 - (twistRootValue H σ.toLieHom.toLinearMap χ)⁻¹ ≠ 0 := by
    intro h
    apply hn0
    rw [← key, show (twistRootValue H σ.toLieHom.toLinearMap χ)⁻¹ - 1 =
      -(1 - (twistRootValue H σ.toLieHom.toLinearMap χ)⁻¹) by ring, h]
    ring
  rw [← key]
  calc _ = B (twistInverse σ.toLieHom.toLinearMap hq hdet e : L)
        (twistInverse σ.toLieHom.toLinearMap hq hdet d : L) *
        (((1 - twistRootValue H σ.toLieHom.toLinearMap χ) *
          (1 - twistRootValue H σ.toLieHom.toLinearMap χ)⁻¹) *
          ((1 - (twistRootValue H σ.toLieHom.toLinearMap χ)⁻¹) *
            (1 - (twistRootValue H σ.toLieHom.toLinearMap χ)⁻¹)⁻¹)) := by
        rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]
        ring
    _ = _ := by ring

end Orbit

end Langlands.Stabilization.Local.Archimedean.ArthurCasimir
