import Langlands.Stabilization.Local.Archimedean.TwistedTorusRoots
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # The discriminant `D_⋆` of a twisted torus as a product over orbits of roots

Let `𝔥` be a split Cartan subalgebra of a finite-dimensional complex Lie algebra `𝔤`, `𝔮` the sum
of its root spaces and `σ` an automorphism normalizing `𝔥`. On the sum of the root spaces of the
orbit `{χ, σχ, …, σ^{n_χ-1}χ}` of a root, `σ` acts by a cyclic matrix with `σ^{n_χ} = (χ)(σ)`, so
`det(1 - σ) = 1 - (χ)(σ)` there (`blockDet_rootOrbit`). Since `𝔤 = 𝔥 ⊕ 𝔮`
(`isCompl_rootSubmodule`) and `𝔮` is the direct sum of these orbit blocks, for the twists
`σ_X = τ(X) ∘ σ₀` of a twisted torus `D_⋆(σ_X) = ∏_ρ (1 - (ρ)(σ_X))` over one root `ρ` of each
orbit, the same set of roots for every `X` (`exists_starDiscriminant_torus_eq_prod`; Mœglin–
Waldspurger IX.1.4, `D_⋆(γ) = ∏_{α ∈ Σ(T)_θ} (1 - (α)(γ))`), and `σ_X` is regular exactly when
`D_⋆(σ_X) ≠ 0` (`isRegularTwist_torus_iff`). -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra Polynomial

namespace Langlands.Stabilization.Local.Archimedean.TwistedTorus

section Blocks

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

open Classical in
/-- The determinant of `f` on a submodule `W` that it preserves (`0` if `f` does not preserve
`W`). -/
def blockDet (f : V →ₗ[K] V) (W : Submodule K V) : K :=
  if h : ∀ x ∈ W, f x ∈ W then LinearMap.det (f.restrict h) else 0

omit [FiniteDimensional K V] in
theorem blockDet_of_mapsTo (f : V →ₗ[K] V) {W : Submodule K V} (h : ∀ x ∈ W, f x ∈ W) :
    blockDet f W = LinearMap.det (f.restrict h) := by
  rw [blockDet]
  split_ifs
  rfl

omit [FiniteDimensional K V] in
theorem blockDet_bot (f : V →ₗ[K] V) : blockDet f ⊥ = 1 := by
  have h : ∀ x ∈ (⊥ : Submodule K V), f x ∈ (⊥ : Submodule K V) := by
    intro x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  rw [blockDet_of_mapsTo f h]
  exact LinearMap.det_eq_one_of_subsingleton _

omit [FiniteDimensional K V] in
theorem mapsTo_sup (f : V →ₗ[K] V) {W₁ W₂ : Submodule K V} (h₁ : ∀ x ∈ W₁, f x ∈ W₁)
    (h₂ : ∀ x ∈ W₂, f x ∈ W₂) : ∀ x ∈ W₁ ⊔ W₂, f x ∈ W₁ ⊔ W₂ := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (h₁ y hy) (h₂ z hz)

/-- The determinant is multiplicative on a direct sum of two invariant submodules. -/
theorem blockDet_sup (f : V →ₗ[K] V) {W₁ W₂ : Submodule K V} (h₁ : ∀ x ∈ W₁, f x ∈ W₁)
    (h₂ : ∀ x ∈ W₂, f x ∈ W₂) (hd : Disjoint W₁ W₂) :
    blockDet f (W₁ ⊔ W₂) = blockDet f W₁ * blockDet f W₂ := by
  have h₁₂ := mapsTo_sup f h₁ h₂
  rw [blockDet_of_mapsTo f h₁₂, blockDet_of_mapsTo f h₁, blockDet_of_mapsTo f h₂]
  let g : (W₁ × W₂) →ₗ[K] ↥(W₁ ⊔ W₂) :=
    LinearMap.coprod (Submodule.inclusion le_sup_left) (Submodule.inclusion le_sup_right)
  have hg : Function.Bijective g := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨a, b⟩ hab
      have h : (a : V) + (b : V) = 0 := congrArg Subtype.val hab
      have ha : (a : V) = -(b : V) := eq_neg_of_add_eq_zero_left h
      have hmem : (a : V) ∈ W₁ ⊓ W₂ := ⟨a.2, ha ▸ W₂.neg_mem b.2⟩
      rw [hd.eq_bot, Submodule.mem_bot] at hmem
      have hb : (b : V) = 0 := by
        rw [hmem, zero_add] at h
        exact h
      exact Prod.ext (Subtype.ext hmem) (Subtype.ext hb)
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
  let e := LinearEquiv.ofBijective g hg
  have hconj : f.restrict h₁₂ = (e : _ →ₗ[K] _) ∘ₗ
      LinearMap.prodMap (f.restrict h₁) (f.restrict h₂) ∘ₗ (e.symm : _ →ₗ[K] _) := by
    ext x
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    simp [e, g, LinearMap.restrict_apply]
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap]

omit [FiniteDimensional K V] in
theorem mapsTo_id_sub {f : V →ₗ[K] V} {W : Submodule K V} (h : ∀ x ∈ W, f x ∈ W) :
    ∀ x ∈ W, (LinearMap.id - f : V →ₗ[K] V) x ∈ W := fun x hx => by
  rw [LinearMap.sub_apply, LinearMap.id_apply]
  exact W.sub_mem hx (h x hx)

omit [FiniteDimensional K V] in
theorem restrict_pow_apply (s : V →ₗ[K] V) {W : Submodule K V} (hs : ∀ x ∈ W, s x ∈ W)
    (k : ℕ) (y : W) : (((s.restrict hs) ^ k) y : V) = (s ^ k) (y : V) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply, ih, pow_succ',
      Module.End.mul_apply]

/-- `det(1 - s) = 1 - c` on the span of `x, s x, …, s^{n-1} x` when these are independent and
`sⁿ x = c x`. -/
theorem blockDet_cyclic (s : V →ₗ[K] V) (x : V) {n : ℕ} (hn : 0 < n) (c : K)
    (hsn : (s ^ n) x = c • x)
    (hli : LinearIndependent K fun k : Fin n => (s ^ (k : ℕ)) x) :
    blockDet (LinearMap.id - s)
      (Submodule.span K (Set.range fun k : Fin n => (s ^ (k : ℕ)) x)) = 1 - c := by
  set b : Fin n → V := fun k => (s ^ (k : ℕ)) x with hb
  set W := Submodule.span K (Set.range b) with hW
  have hs : ∀ y ∈ W, s y ∈ W := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => s y ∈ W) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      by_cases hk : (k : ℕ) + 1 < n
      · have : s (b k) = b ⟨k + 1, hk⟩ := by
          simp only [hb]
          rw [pow_succ' s (k : ℕ), Module.End.mul_apply]
        rw [this]
        exact Submodule.subset_span ⟨_, rfl⟩
      · have hk' : (k : ℕ) + 1 = n := by omega
        have : s (b k) = c • b ⟨0, hn⟩ := by
          simp only [hb]
          rw [← Module.End.mul_apply, ← pow_succ', hk', hsn, pow_zero, Module.End.one_apply]
        rw [this]
        exact W.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    · simp
    · intro y z _ _ hy hz
      rw [map_add]
      exact W.add_mem hy hz
    · intro a y _ hy
      rw [map_smul]
      exact W.smul_mem a hy
  have hsub : ∀ y ∈ W, (LinearMap.id - s : V →ₗ[K] V) y ∈ W := fun y hy => W.sub_mem hy (hs y hy)
  rw [blockDet_of_mapsTo _ hsub]
  set f := s.restrict hs with hf
  have hrestr : (LinearMap.id - s).restrict hsub = 1 - f := by
    ext y
    simp [f]
  rw [hrestr]
  let B := Module.Basis.span hli
  have hB : ∀ k, (B k : V) = b k := fun k => Module.Basis.coe_span_apply hli k
  have hfin : Module.finrank K W = n := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hpow : f ^ n = algebraMap K (Module.End K W) c := by
    apply B.ext
    intro k
    apply Subtype.ext
    rw [restrict_pow_apply, hB, Module.algebraMap_end_apply, Submodule.coe_smul, hB]
    simp only [hb]
    rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, hsn,
      map_smul]
  have hiter : ∀ i : Fin n, (((f ^ (i : ℕ)) (B ⟨0, hn⟩) : W) : V) = b i := by
    intro i
    rw [restrict_pow_apply, hB]
    simp only [hb]
    rw [← Module.End.mul_apply, ← pow_add, add_zero]
  have hchar : f.charpoly = X ^ n - C c := by
    set p := f.charpoly - (X ^ n - C c) with hp
    have hmon := LinearMap.charpoly_monic f
    have hdegc : f.charpoly.natDegree = n := by rw [LinearMap.charpoly_natDegree, hfin]
    have hq : (X ^ n - C c : K[X]).natDegree = n := natDegree_X_pow_sub_C
    have hqm : (X ^ n - C c : K[X]).Monic := monic_X_pow_sub_C c hn.ne'
    have h1 : f.charpoly.coeff n = 1 := by
      have := hmon.coeff_natDegree
      rwa [hdegc] at this
    have h2 : (X ^ n - C c : K[X]).coeff n = 1 := by
      have := hqm.coeff_natDegree
      rwa [hq] at this
    have hhigh : ∀ i, n ≤ i → p.coeff i = 0 := by
      intro i hi
      rw [hp, coeff_sub]
      rcases hi.lt_or_eq with hlt | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (hdegc ▸ hlt),
          coeff_eq_zero_of_natDegree_lt (by rw [hq]; exact hlt), sub_zero]
      · rw [h1, h2, sub_self]
    have hdeg : p.natDegree < n := by
      have : p.natDegree ≤ n - 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        exact hhigh N (by omega)
      omega
    have haeval : aeval f p = 0 := by
      rw [hp, map_sub, LinearMap.aeval_self_charpoly, map_sub, map_pow, aeval_X, aeval_C, hpow,
        sub_self, sub_zero]
    have hlow : ∀ i < n, p.coeff i = 0 := by
      have h0 := congrArg (fun g : Module.End K W => ((g (B ⟨0, hn⟩) : W) : V)) haeval
      simp only [LinearMap.zero_apply, Submodule.coe_zero] at h0
      rw [aeval_eq_sum_range' hdeg, LinearMap.sum_apply, Submodule.coe_sum,
        Finset.sum_range (fun i => ((((p.coeff i) • f ^ i) (B ⟨0, hn⟩) : W) : V))] at h0
      simp only [LinearMap.smul_apply, Submodule.coe_smul, hiter] at h0
      intro i hi
      exact Fintype.linearIndependent_iff.mp hli (fun j : Fin n => p.coeff j) h0 ⟨i, hi⟩
    have hp0 : p = 0 := by
      ext i
      rw [coeff_zero]
      by_cases hi : i < n
      · exact hlow i hi
      · exact hhigh i (not_lt.mp hi)
    rw [hp, sub_eq_zero] at hp0
    exact hp0
  have := LinearMap.eval_charpoly f 1
  rw [map_one, hchar] at this
  rw [← this]
  simp

end Blocks

section Roots

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

variable (H) in
/-- The sum of the root spaces of the weights in a finite set `T`. -/
def rootBlock (T : Finset (H → ℂ)) : Submodule ℂ L :=
  T.sup fun χ => (weightSpace L χ : Submodule ℂ L)

theorem le_rootBlock {T : Finset (H → ℂ)} {χ : H → ℂ} (hχ : χ ∈ T) :
    (weightSpace L χ : Submodule ℂ L) ≤ rootBlock H T :=
  Finset.le_sup (f := fun χ => (weightSpace L χ : Submodule ℂ L)) hχ

theorem rootBlock_empty : rootBlock H (∅ : Finset (H → ℂ)) = (⊥ : Submodule ℂ L) :=
  Finset.sup_empty

variable [FiniteDimensional ℂ L] (σ : L ≃ₗ⁅ℂ⁆ L) (hσ : ∀ h : L, h ∈ H → σ h ∈ H)

/-- The sum of the root spaces of a twist-stable set of weights is stable under the twist. -/
theorem mapsTo_rootBlock {T : Finset (H → ℂ)} (hT : ∀ χ ∈ T, twistWeight σ hσ χ ∈ T) :
    ∀ x ∈ rootBlock H T, σ.toLieHom.toLinearMap x ∈ rootBlock H T := by
  intro x hx
  have hle : rootBlock H T ≤ (rootBlock H T).comap σ.toLieHom.toLinearMap := by
    refine Finset.sup_le fun χ hχ => ?_
    intro y hy
    rw [Submodule.mem_comap]
    exact le_rootBlock (hT χ hχ) (map_mem_weightSpace σ hσ hy)
  exact hle hx

open Classical in
/-- The orbit `{χ, σχ, …, σ^{n_χ - 1} χ}` of a weight under the twist. -/
def rootOrbit (χ : H → ℂ) : Finset (H → ℂ) :=
  (Finset.range (twistOrbitLength H σ.toLieHom.toLinearMap χ)).image
    fun k => (twistWeight σ hσ)^[k] χ

theorem mem_rootOrbit_iff {χ ψ : H → ℂ} :
    ψ ∈ rootOrbit σ hσ χ ↔
      ∃ k < twistOrbitLength H σ.toLieHom.toLinearMap χ, (twistWeight σ hσ)^[k] χ = ψ := by
  classical
  simp only [rootOrbit, Finset.mem_image, Finset.mem_range]

variable (hC : IsSplitCartan H)

include hC in
theorem mem_rootOrbit_self {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) : χ ∈ rootOrbit σ hσ χ :=
  (mem_rootOrbit_iff σ hσ).mpr ⟨0, (twistOrbitLength_spec σ hσ hC hχ).1, rfl⟩

include hC in
theorem twistWeight_mem_rootOrbit {χ ψ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥)
    (hψ : ψ ∈ rootOrbit σ hσ χ) : twistWeight σ hσ ψ ∈ rootOrbit σ hσ χ := by
  obtain ⟨k, hk, rfl⟩ := (mem_rootOrbit_iff σ hσ).mp hψ
  obtain ⟨h1, h2, -⟩ := twistOrbitLength_spec σ hσ hC hχ
  rw [mem_rootOrbit_iff]
  have h3 : (twistWeight σ hσ)^[k + 1] χ = twistWeight σ hσ ((twistWeight σ hσ)^[k] χ) :=
    Function.iterate_succ_apply' _ k χ
  by_cases hk' : k + 1 < twistOrbitLength H σ.toLieHom.toLinearMap χ
  · exact ⟨k + 1, hk', h3⟩
  · refine ⟨0, h1, ?_⟩
    have : k + 1 = twistOrbitLength H σ.toLieHom.toLinearMap χ := by omega
    rw [Function.iterate_zero_apply, ← h3, this, h2]

include hC in
theorem twistWeight_mem_sdiff_rootOrbit [DecidableEq (H → ℂ)] {T : Finset (H → ℂ)}
    (hT : ∀ ψ ∈ T, twistWeight σ hσ ψ ∈ T) {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) {ψ : H → ℂ}
    (hψ : ψ ∈ T \ rootOrbit σ hσ χ) : twistWeight σ hσ ψ ∈ T \ rootOrbit σ hσ χ := by
  rw [Finset.mem_sdiff] at hψ ⊢
  refine ⟨hT ψ hψ.1, fun hmem => hψ.2 ?_⟩
  obtain ⟨k, hk, hkeq⟩ := (mem_rootOrbit_iff σ hσ).mp hmem
  obtain ⟨h1, h2, -⟩ := twistOrbitLength_spec σ hσ hC hχ
  rw [mem_rootOrbit_iff]
  rcases k with _ | k
  · refine ⟨twistOrbitLength H σ.toLieHom.toLinearMap χ - 1, by omega, ?_⟩
    apply twistWeight_injective σ hσ
    have h3 : (twistWeight σ hσ)^[twistOrbitLength H σ.toLieHom.toLinearMap χ - 1 + 1] χ =
        twistWeight σ hσ
          ((twistWeight σ hσ)^[twistOrbitLength H σ.toLieHom.toLinearMap χ - 1] χ) :=
      Function.iterate_succ_apply' _ _ χ
    rw [← h3, Nat.sub_add_cancel h1, h2]
    exact hkeq
  · refine ⟨k, by omega, ?_⟩
    apply twistWeight_injective σ hσ
    exact (Function.iterate_succ_apply' _ k χ).symm.trans hkeq

include hC in
/-- The root space of `σᵏ χ` is the line through `σᵏ x`, for `x ≠ 0` in the root space of `χ`;
so the sum of the root spaces of the orbit is spanned by `x, σ x, …, σ^{n_χ - 1} x`. -/
theorem rootBlock_rootOrbit {χ : H → ℂ} (hχ0 : χ ≠ 0) {x : L} (hx : x ∈ weightSpace L χ)
    (hx0 : x ≠ 0) :
    rootBlock H (rootOrbit σ hσ χ) = Submodule.span ℂ (Set.range
      fun k : Fin (twistOrbitLength H σ.toLieHom.toLinearMap χ) =>
        (σ.toLieHom.toLinearMap ^ (k : ℕ)) x) := by
  apply le_antisymm
  · refine Finset.sup_le fun ψ hψ => ?_
    obtain ⟨k, hk, rfl⟩ := (mem_rootOrbit_iff σ hσ).mp hψ
    intro y hy
    have hmem := pow_mem_weightSpace σ hσ hx k
    have hne : (σ.toLieHom.toLinearMap ^ k) x ≠ 0 := fun h =>
      hx0 (pow_injective σ k (h.trans (map_zero _).symm))
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem hC (iterate_twistWeight_ne_zero σ hσ hχ0 k) hmem hne hy
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact le_rootBlock ((mem_rootOrbit_iff σ hσ).mpr ⟨k, k.2, rfl⟩) (pow_mem_weightSpace σ hσ hx k)

include hσ hC in
theorem linearIndependent_rootOrbit {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) {x : L}
    (hx : x ∈ weightSpace L χ) (hx0 : x ≠ 0) :
    LinearIndependent ℂ fun k : Fin (twistOrbitLength H σ.toLieHom.toLinearMap χ) =>
      (σ.toLieHom.toLinearMap ^ (k : ℕ)) x := by
  have hinj : Function.Injective fun k : Fin (twistOrbitLength H σ.toLieHom.toLinearMap χ) =>
      (twistWeight σ hσ)^[(k : ℕ)] χ := by
    intro k l hkl
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact iterate_twistWeight_ne σ hσ hC hχ h l.2 hkl
    · exact iterate_twistWeight_ne σ hσ hC hχ h k.2 hkl.symm
  exact iSupIndep.linearIndependent _ ((iSupIndep_weightSpace hC).comp hinj)
    (fun k => pow_mem_weightSpace σ hσ hx k)
    (fun k h => hx0 (pow_injective σ k (h.trans (map_zero _).symm)))

include hC in
/-- `det(1 - σ)` on the sum of the root spaces of the orbit of a root `χ` is `1 - (χ)(σ)`. -/
theorem blockDet_rootOrbit {χ : H → ℂ} (hχ0 : χ ≠ 0) (hχ : weightSpace L χ ≠ ⊥) :
    blockDet (LinearMap.id - σ.toLieHom.toLinearMap) (rootBlock H (rootOrbit σ hσ χ)) =
      1 - twistRootValue H σ.toLieHom.toLinearMap χ := by
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_weightSpace_ne_bot hχ
  rw [rootBlock_rootOrbit σ hσ hC hχ0 hx hx0]
  exact blockDet_cyclic _ x (twistOrbitLength_spec σ hσ hC hχ).1 _
    (twistRootValue_spec σ hσ hC hχ0 hχ hx) (linearIndependent_rootOrbit σ hσ hC hχ hx hx0)

end Roots

section RootSubmodule

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

/-- `𝔮` is the sum of the root spaces of the (finitely many) roots. -/
theorem rootSubmodule_eq_rootBlock (hC : IsSplitCartan H) :
    rootSubmodule H = rootBlock H (cartanRoots_finite hC).toFinset := by
  apply le_antisymm
  · refine iSup₂_le fun χ hχ0 => ?_
    by_cases hχ : weightSpace L χ = ⊥
    · intro y hy
      have hy' : y ∈ weightSpace L χ := hy
      rw [hχ, LieSubmodule.mem_bot] at hy'
      rw [hy']
      exact zero_mem _
    · exact le_rootBlock ((Set.Finite.mem_toFinset _).mpr ⟨hχ0, hχ⟩)
  · refine Finset.sup_le fun χ hχ => ?_
    have h := (Set.Finite.mem_toFinset _).mp hχ
    exact le_iSup₂ (f := fun χ (_ : χ ≠ 0) => (weightSpace L χ : Submodule ℂ L)) χ h.1

omit [FiniteDimensional ℂ L] in
/-- `𝔤 = 𝔥 ⊕ 𝔮`. -/
theorem isCompl_rootSubmodule (hC : IsSplitCartan H) :
    IsCompl H.toSubmodule (rootSubmodule H) := by
  rw [← hC.weightSpace_zero]
  refine ⟨(iSupIndep_weightSpace hC).disjoint_biSup (y := {χ | χ ≠ 0}) (by simp), ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  have htop := hC.iSup_weightSpace_eq_top
  rw [← LieSubmodule.toSubmodule_eq_top, LieSubmodule.iSup_toSubmodule] at htop
  rw [← htop]
  refine iSup_le fun χ => ?_
  by_cases hχ : χ = 0
  · subst hχ
    exact le_sup_left
  · exact le_sup_of_le_right
      (le_iSup₂ (f := fun χ (_ : χ ≠ 0) => (weightSpace L χ : Submodule ℂ L)) χ hχ)

omit [FiniteDimensional ℂ L] in
theorem starDiscriminant_eq_blockDet (σ : L →ₗ[ℂ] L)
    (h : ∀ x ∈ rootSubmodule H, σ x ∈ rootSubmodule H) :
    starDiscriminant H σ = blockDet (LinearMap.id - σ) (rootSubmodule H) := by
  rw [blockDet_of_mapsTo _ (mapsTo_id_sub h)]
  unfold starDiscriminant
  split_ifs
  rfl

end RootSubmodule

section TorusRoots

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  (σ₀ : L ≃ₗ⁅ℂ⁆ L) (hσ₀ : ∀ h : L, h ∈ H → σ₀ h ∈ H)
  (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X)) (hC : IsSplitCartan H)

include hσ₀ hτ hC

theorem rootOrbit_torus (X : H) {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) :
    rootOrbit (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) χ = rootOrbit σ₀ hσ₀ χ := by
  unfold rootOrbit
  rw [twistWeight_torus σ₀ hσ₀ τ hτ hC X]
  have h := twistOrbitLength_torus σ₀ hσ₀ τ hτ hC X hχ
  rw [show (σ₀.trans (τ X)).toLieHom.toLinearMap = torusTwist σ₀ τ X from rfl, h]

/-- `det(1 - σ_X)` on the sum of the root spaces of a twist-stable set `T` of roots is a product
of factors `1 - (ρ)(σ_X)` over a set of orbit representatives `ρ` independent of `X`. -/
theorem exists_blockDet_torus_eq_prod (T : Finset (H → ℂ)) (hT : ∀ χ ∈ T, χ ∈ cartanRoots H)
    (hTs : ∀ χ ∈ T, twistWeight σ₀ hσ₀ χ ∈ T) :
    ∃ Rep ⊆ T, ∀ X : H, blockDet (LinearMap.id - torusTwist σ₀ τ X) (rootBlock H T) =
      ∏ ρ ∈ Rep, (1 - twistRootValue H (torusTwist σ₀ τ X) ρ) := by
  classical
  suffices key : ∀ N, ∀ T : Finset (H → ℂ), T.card = N → (∀ χ ∈ T, χ ∈ cartanRoots H) →
      (∀ χ ∈ T, twistWeight σ₀ hσ₀ χ ∈ T) → ∃ Rep ⊆ T, ∀ X : H,
        blockDet (LinearMap.id - torusTwist σ₀ τ X) (rootBlock H T) =
          ∏ ρ ∈ Rep, (1 - twistRootValue H (torusTwist σ₀ τ X) ρ) from key _ T rfl hT hTs
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro T hcardT hT hTs
  rcases T.eq_empty_or_nonempty with rfl | ⟨χ, hχT⟩
  · refine ⟨∅, Finset.Subset.refl _, fun X => ?_⟩
    rw [Finset.prod_empty, rootBlock_empty]
    exact blockDet_bot _
  obtain ⟨hχ0, hχ⟩ := hT χ hχT
  have hOT : rootOrbit σ₀ hσ₀ χ ⊆ T := by
    intro ψ hψ
    obtain ⟨k, -, rfl⟩ := (mem_rootOrbit_iff σ₀ hσ₀).mp hψ
    clear hψ
    induction k with
    | zero => exact hχT
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact hTs _ ihk
  have hχO := mem_rootOrbit_self σ₀ hσ₀ hC hχ
  have hcard : (T \ rootOrbit σ₀ hσ₀ χ).card < N := by
    rw [← hcardT]
    exact Finset.card_lt_card (Finset.sdiff_ssubset hOT ⟨χ, hχO⟩)
  obtain ⟨Rep, hRep, hprod⟩ := ih _ hcard (T \ rootOrbit σ₀ hσ₀ χ) rfl
    (fun ψ hψ => hT ψ (Finset.sdiff_subset hψ))
    (fun ψ hψ => twistWeight_mem_sdiff_rootOrbit σ₀ hσ₀ hC hTs hχ hψ)
  have hχRep : χ ∉ Rep := fun hm => (Finset.mem_sdiff.mp (hRep hm)).2 hχO
  refine ⟨insert χ Rep, Finset.insert_subset hχT (hRep.trans Finset.sdiff_subset), fun X => ?_⟩
  rw [Finset.prod_insert hχRep, ← hprod X]
  have hTeq : rootBlock H T = rootBlock H (rootOrbit σ₀ hσ₀ χ) ⊔
      rootBlock H (T \ rootOrbit σ₀ hσ₀ χ) := by
    unfold rootBlock
    rw [← Finset.sup_union, Finset.union_sdiff_of_subset hOT]
  rw [hTeq]
  have hw := twistWeight_torus σ₀ hσ₀ τ hτ hC X
  have hmO : ∀ ψ ∈ rootOrbit σ₀ hσ₀ χ,
      twistWeight (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) ψ ∈ rootOrbit σ₀ hσ₀ χ := by
    rw [hw]
    exact fun ψ hψ => twistWeight_mem_rootOrbit σ₀ hσ₀ hC hχ hψ
  have hmT : ∀ ψ ∈ T \ rootOrbit σ₀ hσ₀ χ,
      twistWeight (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) ψ ∈
        T \ rootOrbit σ₀ hσ₀ χ := by
    rw [hw]
    exact fun ψ hψ => twistWeight_mem_sdiff_rootOrbit σ₀ hσ₀ hC hTs hχ hψ
  have h1 := mapsTo_rootBlock (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) hmO
  have h2 := mapsTo_rootBlock (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) hmT
  have hdisj : Disjoint (rootBlock H (rootOrbit σ₀ hσ₀ χ))
      (rootBlock H (T \ rootOrbit σ₀ hσ₀ χ)) :=
    ((iSupIndep_weightSpace hC).supIndep' T).disjoint_sup_sup hOT Finset.sdiff_subset
      Finset.disjoint_sdiff
  rw [blockDet_sup (LinearMap.id - torusTwist σ₀ τ X) (mapsTo_id_sub h1) (mapsTo_id_sub h2) hdisj]
  congr 1
  rw [← rootOrbit_torus σ₀ hσ₀ τ hτ hC X hχ]
  exact blockDet_rootOrbit (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) hC hχ0 hχ

theorem mapsTo_rootSubmodule_torus (X : H) :
    ∀ x ∈ rootSubmodule H, torusTwist σ₀ τ X x ∈ rootSubmodule H := by
  rw [rootSubmodule_eq_rootBlock hC]
  refine mapsTo_rootBlock (σ₀.trans (τ X)) (twist_mem σ₀ hσ₀ τ hτ hC X) ?_
  rw [twistWeight_torus σ₀ hσ₀ τ hτ hC X]
  intro χ hχ
  exact (Set.Finite.mem_toFinset _).mpr
    (twistWeight_mem_cartanRoots σ₀ hσ₀ ((Set.Finite.mem_toFinset _).mp hχ))

/-- `D_⋆(σ_X) = ∏_ρ (1 - (ρ)(σ_X))` over a set of representatives `ρ` of the twist orbits of the
roots, independent of `X`. -/
theorem exists_starDiscriminant_torus_eq_prod :
    ∃ Rep ⊆ (cartanRoots_finite hC).toFinset, ∀ X : H,
      starDiscriminant H (torusTwist σ₀ τ X) =
        ∏ ρ ∈ Rep, (1 - twistRootValue H (torusTwist σ₀ τ X) ρ) := by
  obtain ⟨Rep, hRep, h⟩ := exists_blockDet_torus_eq_prod σ₀ hσ₀ τ hτ hC
    (cartanRoots_finite hC).toFinset (fun χ hχ => (Set.Finite.mem_toFinset _).mp hχ)
    (fun χ hχ => (Set.Finite.mem_toFinset _).mpr
      (twistWeight_mem_cartanRoots σ₀ hσ₀ ((Set.Finite.mem_toFinset _).mp hχ)))
  refine ⟨Rep, hRep, fun X => ?_⟩
  rw [starDiscriminant_eq_blockDet _ (mapsTo_rootSubmodule_torus σ₀ hσ₀ τ hτ hC X),
    rootSubmodule_eq_rootBlock hC, h X]

/-- `σ_X` is regular exactly when `D_⋆(σ_X) ≠ 0`. -/
theorem isRegularTwist_torus_iff (X : H) :
    IsRegularTwist H (σ₀.trans (τ X)) ↔ starDiscriminant H (torusTwist σ₀ τ X) ≠ 0 := by
  have hmaps := mapsTo_rootSubmodule_torus σ₀ hσ₀ τ hτ hC X
  rw [starDiscriminant_eq_blockDet _ hmaps, blockDet_of_mapsTo _ (mapsTo_id_sub hmaps), Ne,
    LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]
  have hcompl := isCompl_rootSubmodule hC
  constructor
  · rintro ⟨-, hfix⟩
    rw [LinearMap.ker_eq_bot']
    intro q hq
    have h0 := congrArg Subtype.val hq
    rw [LinearMap.coe_restrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
      ZeroMemClass.coe_zero, sub_eq_zero] at h0
    have hH : (q : L) ∈ H.toSubmodule ⊓ rootSubmodule H := ⟨hfix q h0.symm, q.2⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hH
    exact Subtype.ext hH
  · intro hker
    refine ⟨twist_mem σ₀ hσ₀ τ hτ hC X, fun x hx => ?_⟩
    have hx' : x ∈ H.toSubmodule ⊔ rootSubmodule H := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨h, hh, q, hq, rfl⟩ := Submodule.mem_sup.mp hx'
    have hσh : torusTwist σ₀ τ X h ∈ H := twist_mem σ₀ hσ₀ τ hτ hC X h hh
    have hsum : torusTwist σ₀ τ X h + torusTwist σ₀ τ X q = h + q := by
      rw [← map_add]
      exact hx
    have hdiff : torusTwist σ₀ τ X q - q ∈ H.toSubmodule ⊓ rootSubmodule H := by
      refine ⟨?_, (rootSubmodule H).sub_mem (hmaps q hq) hq⟩
      have : torusTwist σ₀ τ X q - q = h - torusTwist σ₀ τ X h := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm]
        exact hsum
      rw [this]
      exact H.toSubmodule.sub_mem hh hσh
    rw [hcompl.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
    have hk : (⟨q, hq⟩ : rootSubmodule H) ∈
        LinearMap.ker ((LinearMap.id - torusTwist σ₀ τ X).restrict (mapsTo_id_sub hmaps)) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      rw [LinearMap.coe_restrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
        ZeroMemClass.coe_zero]
      exact sub_eq_zero.mpr hdiff.symm
    rw [hker, Submodule.mem_bot] at hk
    have hq0 : q = 0 := congrArg Subtype.val hk
    rw [hq0, add_zero]
    exact hh

end TorusRoots

end Langlands.Stabilization.Local.Archimedean.TwistedTorus
