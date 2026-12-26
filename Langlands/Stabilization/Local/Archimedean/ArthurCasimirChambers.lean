import Langlands.Stabilization.Local.Archimedean.ArthurCasimirReduction

/-! # The decomposition of `𝔤` attached to a chamber of a real Levi datum -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Archimedean.ArthurCasimir

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

section Coordinates

variable (W : WeightBasis H)

/-- The `j`-th coordinate of `[k, x]` is `α_j(k)` times the `j`-th coordinate of `x`. -/
theorem repr_lie (k : H) (x : L) (j : Fin W.n) :
    W.b.repr ⁅(k : L), x⁆ j = W.w j k * W.b.repr x j := by
  have hk : ∀ i, ⁅(k : L), W.b i⁆ = W.w i k • W.b i := fun i =>
    (mem_weightSpace _ _).mp (W.mem i) k
  have h1 : ⁅(k : L), x⁆ = ∑ i, (W.w i k * W.b.repr x i) • W.b i := by
    conv_lhs => rw [← W.b.sum_repr x]
    rw [lie_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_smul, hk, smul_smul, mul_comm]
  rw [h1, W.b.repr_sum_self]

/-- A vector lies in the span of the basis vectors whose weights satisfy `p` if and only if its
nonzero coordinates sit at such vectors. -/
theorem mem_span_weights_iff (p : (H →ₗ[ℂ] ℂ) → Prop) {x : L} :
    x ∈ Submodule.span ℂ (W.b '' {j | p (W.w j)}) ↔ ∀ j, W.b.repr x j ≠ 0 → p (W.w j) := by
  rw [Module.Basis.mem_span_image]
  exact ⟨fun h j hj => h (Finsupp.mem_support_iff.2 hj),
    fun h j hj => h j (Finsupp.mem_support_iff.1 hj)⟩

/-- `x` is a weight vector of weight `λ` for a family `κ` of elements of `𝔥` if and only if its
nonzero coordinates sit at basis vectors whose weights take the values `λ` on `κ`. -/
theorem lie_eq_smul_iff {κ : Type*} (k : κ → H) (lam : κ → ℂ) {x : L} :
    (∀ z, ⁅((k z : H) : L), x⁆ = lam z • x) ↔
      ∀ j, W.b.repr x j ≠ 0 → ∀ z, W.w j (k z) = lam z := by
  constructor
  · intro h j hj z
    have := repr_lie W (k z) x j
    rw [h z, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ hj this).symm
  · intro h z
    apply W.b.repr.injective
    ext j
    rw [repr_lie, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hj : W.b.repr x j = 0
    · rw [hj, mul_zero, mul_zero]
    · rw [h j hj z]

end Coordinates

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (D : RealLeviDatum L H E)

section Signs

/-- `⟪α_a, x⟫ = ⟪α, x⟫` for the restriction `α_a` of `α` to `a` and `x ∈ a`. -/
theorem inner_restrictedRoot (r : E) (x : D.a) :
    ⟪((restrictedRoot D.a r : D.a) : E), (x : E)⟫ = ⟪r, (x : E)⟫ := by
  rw [← Submodule.coe_inner]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right x r

/-- The weights whose restriction to `𝔞` is `⟪r, ·⟫` for some `r ∈ S`. -/
def IsPosOn (S : Finset E) (χ : H → ℂ) : Prop :=
  ∃ r ∈ S, ∀ x : D.a, χ (D.ι x) = ((⟪r, (x : E)⟫ : ℝ) : ℂ)

/-- The weights whose restriction to `𝔞` is `-⟪r, ·⟫` for some `r ∈ S`. -/
def IsNegOn (S : Finset E) (χ : H → ℂ) : Prop :=
  ∃ r ∈ S, ∀ x : D.a, χ (D.ι x) = -((⟪r, (x : E)⟫ : ℝ) : ℂ)

variable {D} {S : Finset E}

theorem exists_regular_of_mem_parabolics (hS : S ∈ parabolics D.R D.a) :
    ∃ h, IsRegular D.R D.a h ∧ S = posSet D.R h := by
  simp only [parabolics, Finset.mem_filter] at hS
  exact hS.2

theorem exists_pos_of_mem_parabolics (hS : S ∈ parabolics D.R D.a) :
    ∃ h : D.a, ∀ r ∈ S, 0 < ⟪r, (h : E)⟫ := by
  obtain ⟨h, hreg, rfl⟩ := exists_regular_of_mem_parabolics hS
  exact ⟨⟨h, hreg.1⟩, fun r hr => (Finset.mem_filter.1 hr).2⟩

theorem not_isNegOn_of_isPosOn (hS : S ∈ parabolics D.R D.a) {χ : H → ℂ}
    (hp : IsPosOn D S χ) : ¬IsNegOn D S χ := by
  rintro ⟨r', hr', h'⟩
  obtain ⟨r, hr, hχ⟩ := hp
  obtain ⟨x, hx⟩ := exists_pos_of_mem_parabolics hS
  have h3 : ⟪r, (x : E)⟫ = -⟪r', (x : E)⟫ := by exact_mod_cast (hχ x).symm.trans (h' x)
  linarith [hx r hr, hx r' hr']

theorem not_zero_of_isPosOn (hS : S ∈ parabolics D.R D.a) {χ : H → ℂ}
    (hp : IsPosOn D S χ) : ¬∀ x : D.a, χ (D.ι x) = 0 := by
  intro h0
  obtain ⟨r, hr, hχ⟩ := hp
  obtain ⟨x, hx⟩ := exists_pos_of_mem_parabolics hS
  have h3 : ⟪r, (x : E)⟫ = 0 := by exact_mod_cast (hχ x).symm.trans (h0 x)
  linarith [hx r hr]

theorem not_zero_of_isNegOn (hS : S ∈ parabolics D.R D.a) {χ : H → ℂ}
    (hn : IsNegOn D S χ) : ¬∀ x : D.a, χ (D.ι x) = 0 := by
  intro h0
  obtain ⟨r, hr, hχ⟩ := hn
  obtain ⟨x, hx⟩ := exists_pos_of_mem_parabolics hS
  have h3 : -⟪r, (x : E)⟫ = 0 := by exact_mod_cast (hχ x).symm.trans (h0 x)
  linarith [hx r hr]

/-- `-α` is a root with `α`. -/
theorem neg_mem_R {r : E} (hr : r ∈ D.R) : -r ∈ D.R := by
  have h := D.isRootSet.2.1 r hr r hr
  have hr0 : r ≠ 0 := fun h0 => D.isRootSet.1 (h0 ▸ hr)
  have hrr : ⟪r, r⟫ ≠ 0 := inner_self_ne_zero.2 hr0
  rwa [mul_div_assoc, div_self hrr, mul_one, two_smul, sub_add_cancel_left] at h

/-- Every root of `𝔥` vanishes on `𝔞`, or is positive or negative for the chamber `S`. -/
theorem zero_or_isPosOn_or_isNegOn (hS : S ∈ parabolics D.R D.a) {χ : H → ℂ}
    (hχ : weightSpace L χ ≠ ⊥) :
    (∀ x : D.a, χ (D.ι x) = 0) ∨ IsPosOn D S χ ∨ IsNegOn D S χ := by
  obtain ⟨h, hreg, rfl⟩ := exists_regular_of_mem_parabolics hS
  obtain ⟨r, hr, hχr⟩ := D.root_restrict χ hχ
  by_cases h0 : ∀ x : D.a, χ (D.ι x) = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨x0, hx0⟩ := h0
  have hrR : r ∈ D.R := hr.resolve_left (by
    rintro rfl
    apply hx0
    rw [hχr]
    simp)
  have hres : restrictedRoot D.a r ≠ 0 := by
    intro hres
    apply hx0
    rw [hχr, ← inner_restrictedRoot D r x0, hres]
    simp
  rcases lt_or_gt_of_ne (hreg.2 r hrR hres) with hneg | hpos
  · refine Or.inr ⟨-r, Finset.mem_filter.2 ⟨neg_mem_R hrR, by rw [inner_neg_left]; linarith⟩,
      fun x => ?_⟩
    rw [hχr, inner_neg_left]
    push_cast
    ring
  · exact Or.inl ⟨r, Finset.mem_filter.2 ⟨hrR, hpos⟩, hχr⟩

end Signs

section Spans

variable (W : WeightBasis H) (S : Finset E)

/-- The span of the basis vectors whose weights vanish on `𝔞`. -/
def zeroSpan : Submodule ℂ L :=
  Submodule.span ℂ (W.b '' {j | (fun χ : H →ₗ[ℂ] ℂ => ∀ x : D.a, χ (D.ι x) = 0) (W.w j)})

/-- The span of the basis vectors whose weights are positive for `S`. -/
def posSpan : Submodule ℂ L :=
  Submodule.span ℂ (W.b '' {j | (fun χ : H →ₗ[ℂ] ℂ => IsPosOn D S ⇑χ) (W.w j)})

/-- The span of the basis vectors whose weights are negative for `S`. -/
def negSpan : Submodule ℂ L :=
  Submodule.span ℂ (W.b '' {j | (fun χ : H →ₗ[ℂ] ℂ => IsNegOn D S ⇑χ) (W.w j)})

variable {D S}

theorem weightSpace_basis_ne_bot (j : Fin W.n) : weightSpace L ⇑(W.w j) ≠ ⊥ :=
  weightSpace_ne_bot_of_mem (W.mem j) (W.b.ne_zero j)

/-- `𝔲_S` is the span of the basis vectors of positive weight. -/
theorem iSup_isPosOn_eq :
    (⨆ (χ : H → ℂ) (_ : ∃ r ∈ S, ∀ x : D.a, χ (D.ι x) = ((⟪r, (x : E)⟫ : ℝ) : ℂ)),
      (weightSpace L χ : Submodule ℂ L)) = posSpan D W S := by
  apply le_antisymm
  · refine iSup₂_le fun χ hχ x hx =>
      (mem_span_weights_iff W (fun ψ : H →ₗ[ℂ] ℂ => IsPosOn D S ⇑ψ)).2 fun j hj => ?_
    have := weight_eq_of_basis_repr_ne_zero W.b (fun i => ⇑(W.w i)) W.mem hx hj
    show IsPosOn D S ⇑(W.w j)
    rw [this]
    exact hχ
  · rw [posSpan, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact (le_iSup₂_of_le (f := fun (χ : H → ℂ)
      (_ : ∃ r ∈ S, ∀ x : D.a, χ (D.ι x) = ((⟪r, (x : E)⟫ : ℝ) : ℂ)) =>
        (weightSpace L χ : Submodule ℂ L)) (⇑(W.w j)) hj le_rfl) (W.mem j)

/-- `𝔲_{S̄}` is the span of the basis vectors of negative weight. -/
theorem iSup_isNegOn_eq :
    (⨆ (χ : H → ℂ) (_ : ∃ r ∈ S, ∀ x : D.a, χ (D.ι x) = -((⟪r, (x : E)⟫ : ℝ) : ℂ)),
      (weightSpace L χ : Submodule ℂ L)) = negSpan D W S := by
  apply le_antisymm
  · refine iSup₂_le fun χ hχ x hx =>
      (mem_span_weights_iff W (fun ψ : H →ₗ[ℂ] ℂ => IsNegOn D S ⇑ψ)).2 fun j hj => ?_
    have := weight_eq_of_basis_repr_ne_zero W.b (fun i => ⇑(W.w i)) W.mem hx hj
    show IsNegOn D S ⇑(W.w j)
    rw [this]
    exact hχ
  · rw [negSpan, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact (le_iSup₂_of_le (f := fun (χ : H → ℂ)
      (_ : ∃ r ∈ S, ∀ x : D.a, χ (D.ι x) = -((⟪r, (x : E)⟫ : ℝ) : ℂ)) =>
        (weightSpace L χ : Submodule ℂ L)) (⇑(W.w j)) hj le_rfl) (W.mem j)

theorem isCompl_zeroSpan (hS : S ∈ parabolics D.R D.a) :
    IsCompl (zeroSpan D W) (posSpan D W S ⊔ negSpan D W S) := by
  have hT : IsCompl {j | (fun χ : H →ₗ[ℂ] ℂ => ∀ x : D.a, χ (D.ι x) = 0) (W.w j)}
      ({j | (fun χ : H →ₗ[ℂ] ℂ => IsPosOn D S ⇑χ) (W.w j)} ∪
        {j | (fun χ : H →ₗ[ℂ] ℂ => IsNegOn D S ⇑χ) (W.w j)}) := by
    constructor
    · rw [Set.disjoint_left]
      rintro j h0 (hp | hn)
      · exact not_zero_of_isPosOn hS hp h0
      · exact not_zero_of_isNegOn hS hn h0
    · rw [codisjoint_iff]
      refine Set.eq_univ_of_forall fun j => ?_
      rcases zero_or_isPosOn_or_isNegOn hS (weightSpace_basis_ne_bot W j) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have := W.b.linearIndependent.isCompl_span_image W.b.span_eq hT
  rwa [Set.image_union, Submodule.span_union] at this

theorem disjoint_posSpan_negSpan (hS : S ∈ parabolics D.R D.a) :
    Disjoint (posSpan D W S) (negSpan D W S) := by
  apply W.b.linearIndependent.disjoint_span_image
  rw [Set.disjoint_left]
  intro j hp hn
  exact not_isNegOn_of_isPosOn hS hp hn

end Spans

section Split

/-- An orthonormal basis of `a`. -/
def onb : OrthonormalBasis (Fin (Module.finrank ℝ D.a)) ℝ D.a :=
  stdOrthonormalBasis ℝ D.a

/-- The embedding `a → 𝔤`, as a real-linear map. -/
def ιL : D.a →ₗ[ℝ] L :=
  (H.toSubmodule.subtype.restrictScalars ℝ).comp D.ι

theorem ιL_apply (y : D.a) : ιL D y = ((D.ι y : H) : L) := rfl

/-- The expansion of `ι y` in the orthonormal basis. -/
theorem ι_eq_sum (y : D.a) : ((D.ι y : H) : L) =
    ∑ k, ((⟪((onb D k : D.a) : E), (y : E)⟫ : ℝ) : ℂ) • ((D.ι (onb D k) : H) : L) := by
  rw [← ιL_apply]
  conv_lhs => rw [← (onb D).sum_repr' y]
  simp only [map_sum, map_smul, ← Complex.coe_smul, ιL_apply, Submodule.coe_inner]

theorem B_onb (k l : Fin (Module.finrank ℝ D.a)) :
    D.B ((D.ι (onb D k) : H) : L) ((D.ι (onb D l) : H) : L) = if k = l then 1 else 0 := by
  rw [D.B_real, ← Submodule.coe_inner, orthonormal_iff_ite.1 (onb D).orthonormal k l]
  split_ifs <;> simp

theorem B_sum_onb (c : Fin (Module.finrank ℝ D.a) → ℂ) (l : Fin (Module.finrank ℝ D.a)) :
    D.B (∑ k, c k • ((D.ι (onb D k) : H) : L)) ((D.ι (onb D l) : H) : L) = c l := by
  rw [LinearMap.map_sum₂]
  simp [B_onb]

/-- The elements of `A` are the complex combinations of the orthonormal basis. -/
theorem mem_A_iff {x : L} :
    x ∈ D.A ↔ ∃ c : Fin (Module.finrank ℝ D.a) → ℂ, ∑ k, c k • ((D.ι (onb D k) : H) : L) = x := by
  rw [← Submodule.mem_span_range_iff_exists_fun (R := ℂ)
    (v := fun k => ((D.ι (onb D k) : H) : L))]
  constructor
  · intro hx
    rw [← LieSubalgebra.mem_toSubmodule, ← D.span_eq] at hx
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨y, rfl⟩
    simp only [SetLike.mem_coe]
    rw [ι_eq_sum D y]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro hx
    rw [← LieSubalgebra.mem_toSubmodule, ← D.span_eq]
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨onb D k, rfl⟩

theorem mem_m₁_iff {x : L} :
    x ∈ D.m₁ ↔ (∀ z ∈ D.A, ⁅z, x⁆ = 0) ∧ ∀ y : D.a, D.B x ((D.ι y : H) : L) = 0 := by
  rw [← LieSubalgebra.mem_coe, D.m₁_eq]
  rfl

theorem disjoint_m₁_A : Disjoint D.m₁.toSubmodule D.A.toSubmodule := by
  rw [Submodule.disjoint_def]
  intro x hm hA
  obtain ⟨c, rfl⟩ := (mem_A_iff D).1 hA
  have hc : c = 0 := funext fun l => by
    rw [← B_sum_onb D c l]
    exact ((mem_m₁_iff D).1 hm).2 (onb D l)
  simp [hc]

/-- Every `x ∈ 𝔤` has a `B`-orthogonal projection `a₀` to `A`. -/
theorem exists_orthogonal_mem_A (x : L) :
    ∃ a₀ ∈ D.A, ∀ y : D.a, D.B (x - a₀) ((D.ι y : H) : L) = 0 := by
  refine ⟨∑ k, D.B x ((D.ι (onb D k) : H) : L) • ((D.ι (onb D k) : H) : L),
    (mem_A_iff D).2 ⟨_, rfl⟩, fun y => ?_⟩
  rw [ι_eq_sum D y, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_smul, LinearMap.map_sub₂, B_sum_onb, sub_self, smul_zero]

theorem A_le : D.A.toSubmodule ≤ H.toSubmodule := by
  rw [← D.span_eq, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  exact (D.ι y).2

theorem lie_eq_zero_of_mem_cartan (hH : IsLieAbelian H) {x y : L} (hx : x ∈ H) (hy : y ∈ H) :
    ⁅x, y⁆ = 0 := by
  have := hH
  have h0 := trivial_lie_zero H H ⟨x, hx⟩ ⟨y, hy⟩
  simpa using congrArg ((↑) : H → L) h0

theorem isLieAbelian_A (hC : IsSplitCartan H) : IsLieAbelian D.A :=
  ⟨fun x y => Subtype.ext (by
    simpa using lie_eq_zero_of_mem_cartan hC.isLieAbelian (A_le D x.2) (A_le D y.2))⟩

theorem mem_zeroSpan_iff (W : WeightBasis H) {x : L} :
    x ∈ zeroSpan D W ↔ ∀ y : D.a, ⁅((D.ι y : H) : L), x⁆ = 0 := by
  have h := lie_eq_smul_iff W (fun y : D.a => D.ι y) (fun _ => (0 : ℂ)) (x := x)
  simp only [zero_smul] at h
  exact (mem_span_weights_iff W (fun χ : H →ₗ[ℂ] ℂ => ∀ y : D.a, χ (D.ι y) = 0)).trans h.symm

theorem lie_A_eq_zero {x : L} (hx : ∀ y : D.a, ⁅((D.ι y : H) : L), x⁆ = 0) {z : L}
    (hz : z ∈ D.A) : ⁅z, x⁆ = 0 := by
  obtain ⟨c, rfl⟩ := (mem_A_iff D).1 hz
  simp [sum_lie, smul_lie, hx]

/-- `𝔪 = 𝔪₁ ⊕ A`. -/
theorem zeroSpan_eq (hC : IsSplitCartan H) (W : WeightBasis H) :
    zeroSpan D W = D.m₁.toSubmodule ⊔ D.A.toSubmodule := by
  apply le_antisymm
  · intro x hx
    have hx' := (mem_zeroSpan_iff D W).1 hx
    obtain ⟨a₀, ha₀, hB⟩ := exists_orthogonal_mem_A D x
    have hm : x - a₀ ∈ D.m₁ := by
      rw [mem_m₁_iff]
      refine ⟨fun z hz => ?_, hB⟩
      rw [lie_sub, lie_A_eq_zero D hx' hz,
        lie_eq_zero_of_mem_cartan hC.isLieAbelian (A_le D hz) (A_le D ha₀), sub_zero]
    rw [← sub_add_cancel x a₀]
    exact Submodule.add_mem_sup hm ha₀
  · refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · rw [mem_zeroSpan_iff]
      exact fun y => ((mem_m₁_iff D).1 hx).1 _ (D.ι_mem_A y)
    · rw [mem_zeroSpan_iff]
      exact fun y => lie_eq_zero_of_mem_cartan hC.isLieAbelian (D.ι y).2 (A_le D hx)

variable [FiniteDimensional ℂ L] {S : Finset E}

/-- `𝔤 = 𝔭₁ ⊕ (A ⊕ 𝔲_{S̄})` for a chamber `S`. -/
theorem isCompl_P₁ (hC : IsSplitCartan H) (hS : S ∈ parabolics D.R D.a) :
    IsCompl (D.P₁ S).toSubmodule (D.A.toSubmodule ⊔ (D.V S).toSubmodule) := by
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  rw [D.P₁_eq S hS, D.V_eq S hS, iSup_isPosOn_eq W, iSup_isNegOn_eq W]
  have h0 := isCompl_zeroSpan W hS
  have hpn := disjoint_posSpan_negSpan W hS
  have hm := zeroSpan_eq D hC W
  have hmA := disjoint_m₁_A D
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    obtain ⟨m, hm', u, hu, rfl⟩ := Submodule.mem_sup.1 hx1
    obtain ⟨a, ha, v, hv, hx⟩ := Submodule.mem_sup.1 hx2
    have h1 : m - a ∈ zeroSpan D W :=
      hm ▸ sub_mem (Submodule.mem_sup_left hm') (Submodule.mem_sup_right ha)
    have h2 : v - u ∈ posSpan D W S ⊔ negSpan D W S :=
      sub_mem (Submodule.mem_sup_right hv) (Submodule.mem_sup_left hu)
    have h3 : m - a = v - u := by
      rw [sub_eq_sub_iff_add_eq_add, ← hx, add_comm]
    have h4 : m - a = 0 := Submodule.disjoint_def.1 h0.1 _ h1 (h3 ▸ h2)
    have h5 : v - u = 0 := h3 ▸ h4
    rw [sub_eq_zero] at h4 h5
    have hu0 : u = 0 := Submodule.disjoint_def.1 hpn _ hu (h5 ▸ hv)
    have hm0 : m = 0 := Submodule.disjoint_def.1 hmA _ hm' (h4 ▸ ha)
    rw [hm0, hu0, add_zero]
  · rw [codisjoint_iff, sup_sup_sup_comm, ← hm, h0.sup_eq_top]

/-- `A ∩ 𝔲_{S̄} = 0`. -/
theorem A_inf_V (hC : IsSplitCartan H) (hS : S ∈ parabolics D.R D.a) :
    D.A.toSubmodule ⊓ (D.V S).toSubmodule = ⊥ := by
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  rw [D.V_eq S hS, iSup_isNegOn_eq W, ← disjoint_iff]
  have hA : D.A.toSubmodule ≤ zeroSpan D W := (zeroSpan_eq D hC W) ▸ le_sup_right
  exact ((isCompl_zeroSpan W hS).1.mono_right le_sup_right).mono_left hA

end Split

end Langlands.Stabilization.Local.Archimedean.ArthurCasimir
