import Langlands.Stabilization.Local.Archimedean.ArthurCasimir
import Langlands.Algebra.HarishChandra.VermaChamberIdeal

/-! # Weight spaces, invariant forms and twists of a split Cartan subalgebra -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra

namespace Langlands.Stabilization.Local.Archimedean.ArthurCasimir

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

section Form

variable (B : LinearMap.BilinForm ℂ L) (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
include hInv

/-- An invariant form pairs two weight spaces trivially unless the weights are opposite. -/
theorem form_eq_zero_of_add_ne_zero {χ ψ : H → ℂ} {x y : L} (hx : x ∈ weightSpace L χ)
    (hy : y ∈ weightSpace L ψ) (h : χ + ψ ≠ 0) : B x y = 0 := by
  obtain ⟨h0, hh⟩ : ∃ h0 : H, χ h0 + ψ h0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  have hx' : ⁅(h0 : L), x⁆ = χ h0 • x := (mem_weightSpace _ _).mp hx h0
  have hy' : ⁅(h0 : L), y⁆ = ψ h0 • y := (mem_weightSpace _ _).mp hy h0
  have h1 : B ⁅(h0 : L), x⁆ y = -B x ⁅(h0 : L), y⁆ := by
    rw [← lie_skew, LinearMap.map_neg₂, hInv]
  rw [hx', hy', LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul] at h1
  have : (χ h0 + ψ h0) * B x y = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left hh

/-- The dual basis of a basis of weight vectors consists of weight vectors of the opposite
weights. -/
theorem dualBasis_mem_weightSpace (hB : B.Nondegenerate) {n : ℕ} (b : Module.Basis (Fin n) ℂ L)
    (w : Fin n → H → ℂ) (hb : ∀ i, b i ∈ weightSpace L (w i)) (i : Fin n) :
    B.dualBasis hB b i ∈ weightSpace L (-w i) := by
  rw [mem_weightSpace]
  intro h
  set d := B.dualBasis hB b i
  have key : ∀ j, B (⁅(h : L), d⁆ - (-w i) h • d) (b j) = 0 := by
    intro j
    have hj : ⁅(h : L), b j⁆ = w j h • b j := (mem_weightSpace _ _).mp (hb j) h
    have h1 : B ⁅(h : L), d⁆ (b j) = -B d ⁅(h : L), b j⁆ := by
      rw [← lie_skew, LinearMap.map_neg₂, hInv]
    rw [LinearMap.map_sub₂, h1, hj, map_smul, LinearMap.map_smul₂,
      LinearMap.BilinForm.apply_dualBasis_left]
    split_ifs with hji
    · subst hji
      simp
    · simp
  have h0 : ⁅(h : L), d⁆ - (-w i) h • d = 0 := by
    apply hB.1
    intro m
    have := b.ext (f₁ := B (⁅(h : L), d⁆ - (-w i) h • d)) (f₂ := 0) (fun j => by
      rw [key j, LinearMap.zero_apply])
    rw [this, LinearMap.zero_apply]
  exact sub_eq_zero.mp h0

end Form

/-- A nonzero vector lies in at most one weight space. -/
theorem weight_eq_of_mem {χ ψ : H → ℂ} {x : L} (hx : x ∈ weightSpace L χ)
    (hy : x ∈ weightSpace L ψ) (h0 : x ≠ 0) : χ = ψ := by
  funext h
  rw [mem_weightSpace] at hx hy
  exact smul_left_injective ℂ h0 ((hx h).symm.trans (hy h))

section Twist

variable [FiniteDimensional ℂ L] (σ : L ≃ₗ⁅ℂ⁆ L) (hσ : ∀ h : L, h ∈ H → σ h ∈ H)

/-- The restriction of `σ` to `𝔥`, as a linear map. -/
def cartanTwistMap : H →ₗ[ℂ] H where
  toFun h := ⟨σ h, hσ h h.2⟩
  map_add' x y := Subtype.ext (map_add σ (x : L) (y : L))
  map_smul' c x := Subtype.ext (map_smul σ c (x : L))

theorem cartanTwistMap_bijective : Function.Bijective (cartanTwistMap σ hσ) := by
  have hinj : Function.Injective (cartanTwistMap σ hσ) := fun x y hxy =>
    Subtype.ext (σ.injective (congrArg Subtype.val hxy))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The restriction of `σ` to `𝔥`, as a linear equivalence. -/
def cartanTwist : H ≃ₗ[ℂ] H :=
  LinearEquiv.ofBijective _ (cartanTwistMap_bijective σ hσ)

theorem cartanTwist_apply (h : H) : ((cartanTwist σ hσ h : H) : L) = σ h := rfl

theorem cartanTwist_symm_apply (h : H) : σ ((cartanTwist σ hσ).symm h : L) = h := by
  have := cartanTwist_apply σ hσ ((cartanTwist σ hσ).symm h)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this.symm

/-- The action of `σ` on weights of `𝔥`: `(σ χ)(h) = χ(σ⁻¹ h)`. -/
def twistWeight (χ : H → ℂ) : H → ℂ :=
  χ ∘ (cartanTwist σ hσ).symm

theorem twistWeight_injective : Function.Injective (twistWeight σ hσ) := by
  intro χ ψ h
  funext x
  have := congrFun h (cartanTwist σ hσ x)
  simpa [twistWeight] using this

theorem twistWeight_neg (χ : H → ℂ) : twistWeight σ hσ (-χ) = -twistWeight σ hσ χ := rfl

theorem iterate_twistWeight_neg (k : ℕ) (χ : H → ℂ) :
    (twistWeight σ hσ)^[k] (-χ) = -(twistWeight σ hσ)^[k] χ := by
  induction k generalizing χ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, twistWeight_neg, ih]

/-- Weights do not change at the points of `𝔥` fixed by `σ`. -/
theorem iterate_twistWeight_apply_of_fixed {h : H} (hh : σ (h : L) = h) (k : ℕ)
    (χ : H → ℂ) : (twistWeight σ hσ)^[k] χ h = χ h := by
  have hs : (cartanTwist σ hσ).symm h = h := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext hh.symm
  induction k generalizing χ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    change χ ((cartanTwist σ hσ).symm h) = χ h
    rw [hs]

/-- `σ` maps the weight space of `χ` into that of `σ χ`. -/
theorem map_mem_weightSpace {χ : H → ℂ} {x : L} (hx : x ∈ weightSpace L χ) :
    σ x ∈ weightSpace L (twistWeight σ hσ χ) := by
  rw [mem_weightSpace] at hx ⊢
  intro h
  have e : ⁅((cartanTwist σ hσ).symm h : L), x⁆ = χ ((cartanTwist σ hσ).symm h) • x :=
    hx ((cartanTwist σ hσ).symm h)
  change ⁅(h : L), σ x⁆ = χ ((cartanTwist σ hσ).symm h) • σ x
  conv_lhs => rw [← cartanTwist_symm_apply σ hσ h]
  rw [← LieEquiv.map_lie, e, map_smul]

theorem pow_mem_weightSpace {χ : H → ℂ} {x : L} (hx : x ∈ weightSpace L χ) (k : ℕ) :
    (σ.toLieHom.toLinearMap ^ k) x ∈ weightSpace L ((twistWeight σ hσ)^[k] χ) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
    exact map_mem_weightSpace σ hσ ih

omit [FiniteDimensional ℂ L] in
theorem pow_injective (k : ℕ) : Function.Injective (σ.toLieHom.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  exact σ.injective.iterate k

omit [FiniteDimensional ℂ L] in
/-- `σ` preserves an invariant form if and only if its powers do. -/
theorem form_pow (B : LinearMap.BilinForm ℂ L) (hσB : ∀ x y : L, B (σ x) (σ y) = B x y)
    (k : ℕ) (x y : L) :
    B ((σ.toLieHom.toLinearMap ^ k) x) ((σ.toLieHom.toLinearMap ^ k) y) = B x y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply]
    exact (ih _ _).trans (hσB x y)

theorem map_pow_weightSpace_eq_iff {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) (n : ℕ) :
    (weightSpace L χ : Submodule ℂ L).map (σ.toLieHom.toLinearMap ^ n) = weightSpace L χ ↔
      (twistWeight σ hσ)^[n] χ = χ := by
  constructor
  · intro h
    obtain ⟨e, he, he0⟩ := exists_ne_zero_of_weightSpace_ne_bot hχ
    have h1 : (σ.toLieHom.toLinearMap ^ n) e ∈ (weightSpace L χ : Submodule ℂ L) :=
      h ▸ Submodule.mem_map_of_mem he
    exact (weight_eq_of_mem (pow_mem_weightSpace σ hσ he n) h1
      ((map_ne_zero_iff _ (pow_injective σ n)).mpr he0))
  · intro h
    have hle : (weightSpace L χ : Submodule ℂ L).map (σ.toLieHom.toLinearMap ^ n) ≤
        weightSpace L χ := by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      have := pow_mem_weightSpace σ hσ hx n
      rw [h] at this
      exact this
    exact Submodule.eq_of_le_of_finrank_eq hle
      (Submodule.equivMapOfInjective _ (pow_injective σ n) _).finrank_eq.symm

variable (hC : IsSplitCartan H)
include hσ hC

theorem exists_iterate_twistWeight_eq {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) :
    ∃ n, 0 < n ∧ (twistWeight σ hσ)^[n] χ = χ := by
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  have hfin : {ψ : H → ℂ | weightSpace L ψ ≠ ⊥}.Finite := by
    apply (Set.finite_range fun i => ⇑(W.w i)).subset
    intro ψ hψ
    obtain ⟨i, hi⟩ := W.exists_index hψ
    exact ⟨i, hi⟩
  obtain ⟨e, he, he0⟩ := exists_ne_zero_of_weightSpace_ne_bot hχ
  have hmem : ∀ k, (twistWeight σ hσ)^[k] χ ∈ {ψ : H → ℂ | weightSpace L ψ ≠ ⊥} := fun k =>
    weightSpace_ne_bot_of_mem (pow_mem_weightSpace σ hσ he k)
      ((map_ne_zero_iff _ (pow_injective σ k)).mpr he0)
  obtain ⟨m, n, hmn, hEq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  refine ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
  apply (twistWeight_injective σ hσ).iterate m
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn.le]
  exact hEq.symm

/-- `n_χ` is the least `n ≥ 1` with `σⁿ χ = χ`. -/
theorem twistOrbitLength_spec {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) :
    0 < twistOrbitLength H σ.toLieHom.toLinearMap χ ∧
      (twistWeight σ hσ)^[twistOrbitLength H σ.toLieHom.toLinearMap χ] χ = χ ∧
      ∀ k, 0 < k → k < twistOrbitLength H σ.toLieHom.toLinearMap χ →
        (twistWeight σ hσ)^[k] χ ≠ χ := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (weightSpace L χ : Submodule ℂ L).map
      (σ.toLieHom.toLinearMap ^ n) = weightSpace L χ := by
    obtain ⟨n, hn, h⟩ := exists_iterate_twistWeight_eq σ hσ hC hχ
    exact ⟨n, hn, (map_pow_weightSpace_eq_iff σ hσ hχ n).mpr h⟩
  unfold twistOrbitLength
  simp only [hex, ↓reduceDIte]
  refine ⟨(Nat.find_spec hex).1,
    (map_pow_weightSpace_eq_iff σ hσ hχ _).mp (Nat.find_spec hex).2, ?_⟩
  intro k hk hlt heq
  exact Nat.find_min hex hlt ⟨hk, (map_pow_weightSpace_eq_iff σ hσ hχ k).mpr heq⟩

/-- The weights `σᵏ χ`, `0 ≤ k < n_χ`, are distinct. -/
theorem iterate_twistWeight_ne {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) {k l : ℕ} (hkl : k < l)
    (hl : l < twistOrbitLength H σ.toLieHom.toLinearMap χ) :
    (twistWeight σ hσ)^[k] χ ≠ (twistWeight σ hσ)^[l] χ := by
  intro h
  apply (twistOrbitLength_spec σ hσ hC hχ).2.2 (l - k) (Nat.sub_pos_of_lt hkl) (by omega)
  apply (twistWeight_injective σ hσ).iterate k
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkl.le]
  exact h.symm

/-- `σ^{n_χ}` acts on the root space of `χ` by the scalar `(χ)(σ)`. -/
theorem twistRootValue_spec {χ : H → ℂ} (hχ0 : χ ≠ 0) (hχ : weightSpace L χ ≠ ⊥) {x : L}
    (hx : x ∈ weightSpace L χ) :
    (σ.toLieHom.toLinearMap ^ twistOrbitLength H σ.toLieHom.toLinearMap χ) x =
      twistRootValue H σ.toLieHom.toLinearMap χ • x := by
  classical
  obtain ⟨e, he, he0⟩ := exists_ne_zero_of_weightSpace_ne_bot hχ
  have hrank := hC.finrank_weightSpace χ hχ0 hχ
  have hmul : ∀ y ∈ weightSpace L χ, ∃ c : ℂ, c • e = y := by
    intro y hy
    have he0' : (⟨e, he⟩ : weightSpace L χ) ≠ 0 := fun h => he0 (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ he0').mp hrank ⟨y, hy⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have hσn : (σ.toLieHom.toLinearMap ^ twistOrbitLength H σ.toLieHom.toLinearMap χ) e ∈
      weightSpace L χ := by
    have := pow_mem_weightSpace σ hσ he (twistOrbitLength H σ.toLieHom.toLinearMap χ)
    rwa [(twistOrbitLength_spec σ hσ hC hχ).2.1] at this
  obtain ⟨c, hc⟩ := hmul _ hσn
  have hex : ∃ c : ℂ, ∀ x ∈ weightSpace L χ,
      (σ.toLieHom.toLinearMap ^ twistOrbitLength H σ.toLieHom.toLinearMap χ) x = c • x := by
    refine ⟨c, fun y hy => ?_⟩
    obtain ⟨β, rfl⟩ := hmul y hy
    rw [map_smul, ← hc, smul_comm]
  unfold twistRootValue
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec x hx

/-- Orthogonality of the orbit: `∑_{k,l < n_χ} B(σᵏ e, σˡ d) = n_χ B(e, d)` for `e` of weight
`χ` and `d` of weight `-χ`. -/
theorem orbit_form_sum (B : LinearMap.BilinForm ℂ L)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hσB : ∀ x y : L, B (σ x) (σ y) = B x y)
    {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) {e d : L} (he : e ∈ weightSpace L χ)
    (hd : d ∈ weightSpace L (-χ)) :
    ∑ k ∈ Finset.range (twistOrbitLength H σ.toLieHom.toLinearMap χ),
      ∑ l ∈ Finset.range (twistOrbitLength H σ.toLieHom.toLinearMap χ),
        B ((σ.toLieHom.toLinearMap ^ k) e) ((σ.toLieHom.toLinearMap ^ l) d) =
      twistOrbitLength H σ.toLieHom.toLinearMap χ • B e d := by
  have hinner : ∀ k ∈ Finset.range (twistOrbitLength H σ.toLieHom.toLinearMap χ),
      ∑ l ∈ Finset.range (twistOrbitLength H σ.toLieHom.toLinearMap χ),
        B ((σ.toLieHom.toLinearMap ^ k) e) ((σ.toLieHom.toLinearMap ^ l) d) = B e d := by
    intro k hk
    rw [Finset.sum_eq_single k]
    · exact form_pow σ B hσB k e d
    · intro l hl hlk
      apply form_eq_zero_of_add_ne_zero B hInv (pow_mem_weightSpace σ hσ he k)
        (pow_mem_weightSpace σ hσ hd l)
      rw [iterate_twistWeight_neg, ← sub_eq_add_neg, sub_ne_zero]
      rcases lt_or_gt_of_ne hlk with h | h
      · exact (iterate_twistWeight_ne σ hσ hC hχ h (Finset.mem_range.mp hk)).symm
      · exact iterate_twistWeight_ne σ hσ hC hχ h (Finset.mem_range.mp hl)
    · intro hk'
      exact absurd hk hk'
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range]

end Twist

section Decomposition

/-- A nonzero weight space lies in `𝔮`. -/
theorem weightSpace_le_rootSubmodule {χ : H → ℂ} (hχ : χ ≠ 0) :
    (weightSpace L χ : Submodule ℂ L) ≤ rootSubmodule H :=
  le_iSup₂_of_le χ hχ le_rfl

/-- `𝔮` is spanned by the basis vectors of nonzero weight. -/
theorem rootSubmodule_eq_span (W : WeightBasis H) :
    rootSubmodule H = Submodule.span ℂ (W.b '' {i | ⇑(W.w i) ≠ 0}) := by
  classical
  have := W.span_of_weights (fun χ => χ ≠ 0)
  rw [rootSubmodule, this]
  simp

/-- `𝔥` is spanned by the basis vectors of weight zero. -/
theorem cartan_eq_span (hC : IsSplitCartan H) (W : WeightBasis H) :
    H.toSubmodule = Submodule.span ℂ (W.b '' {i | ⇑(W.w i) = 0}) := by
  classical
  have := W.span_of_weights (fun χ => χ = 0)
  rw [← hC.weightSpace_zero]
  simpa [iSup_iSup_eq_left] using this

/-- `𝔤 = 𝔥 ⊕ 𝔮`. -/
theorem isCompl_cartan_rootSubmodule [FiniteDimensional ℂ L] (hC : IsSplitCartan H) :
    IsCompl H.toSubmodule (rootSubmodule H) := by
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  rw [cartan_eq_span hC W, rootSubmodule_eq_span W]
  exact W.b.linearIndependent.isCompl_span_image W.b.span_eq isCompl_compl

/-- An invariant form pairs `𝔥` and `𝔮` trivially. -/
theorem form_cartan_rootSubmodule_eq_zero (hC : IsSplitCartan H) (B : LinearMap.BilinForm ℂ L)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) {x y : L} (hx : x ∈ rootSubmodule H)
    (hy : y ∈ H) : B x y = 0 := by
  have hy' : y ∈ weightSpace L (0 : H → ℂ) := by
    rw [← LieSubmodule.mem_toSubmodule, hC.weightSpace_zero]
    exact hy
  have : x ∈ LinearMap.ker (B.flip y) := by
    refine Submodule.iSup_induction (p := fun χ : H → ℂ =>
      ⨆ (_ : χ ≠ 0), (weightSpace L χ : Submodule ℂ L)) (motive := fun x => x ∈ LinearMap.ker (B.flip y)) hx ?_ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    intro χ z hz
    by_cases hχ : χ = 0
    · simp only [hχ, ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hz
      rw [hz]
      exact Submodule.zero_mem _
    · rw [iSup_pos hχ] at hz
      change B z y = 0
      exact form_eq_zero_of_add_ne_zero B hInv hz hy' (by simpa using hχ)
  simpa using this

/-- Elements commuting with the whole Lie algebra lie in `𝔥`. -/
theorem mem_cartan_of_central (hC : IsSplitCartan H) {x : L} (hx : ∀ y : L, ⁅y, x⁆ = 0) :
    x ∈ H := by
  have : x ∈ weightSpace L (0 : H → ℂ) := by
    rw [mem_weightSpace]
    intro h
    rw [Pi.zero_apply, zero_smul]
    exact hx h
  rw [← LieSubmodule.mem_toSubmodule, hC.weightSpace_zero] at this
  exact this

end Decomposition

end Langlands.Stabilization.Local.Archimedean.ArthurCasimir
