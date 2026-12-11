import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel
import Langlands.BaseChange.Unitary.SimilitudeCartan
import Langlands.BaseChange.Unitary.SimilitudeChartMultiplierNorms
import Langlands.BaseChange.Unitary.SimilitudeEtaleTopology
import Langlands.AllField.LocalField.Foundation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Multipliers of the radical and of the torus norm in the chart products

See `SimilitudeChartTorus.md`.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Points of the upper unitriangular radical have multiplier one. -/
theorem multiplier_eq_one_of_mem_N [NeZero n] {u : C.G} (hu : u ∈ C.N) : C.multiplier u = 1 := by
  have hu' : (∀ i j : Fin n, j < i → C.linearMatrix u i j = 0) ∧
      ∀ i : Fin n, C.linearMatrix u i i = 1 := hu
  have hlow (w : C.unitary.W) (i j : Fin n) (hij : j < i) : (C.matrixUnit u).val w i j = 0 :=
    congrFun (hu'.1 i j hij) w
  have hdiag (w : C.unitary.W) (i : Fin n) : (C.matrixUnit u).val w i i = 1 :=
    congrFun (hu'.2 i) w
  apply Units.ext
  apply C.scalar_closedEmbedding.injective
  funext w
  have h := congrArg (fun X => X 0 0) (C.matrixUnit_mul_adjoint_at u w)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h
  rw [Units.val_one, map_one, Pi.one_apply, ← h, Fintype.sum_eq_single 0]
  · rw [C.adjoint_entry, hdiag, hdiag, map_one, mul_one]
  · intro k hk
    have hpos : (0 : Fin n) < k := lt_of_le_of_ne (Fin.zero_le k) (Ne.symm hk)
    rw [C.adjoint_entry, hlow _ _ _ (Fin.rev_lt_rev.mpr hpos), map_zero, mul_zero]

/-- A coefficient has compact powers exactly when it is integral at every index. -/
theorem hasCompactPowers_iff (x : C.M) :
    HasCompactPowers x ↔ ∀ w, x w ∈ (C.unitary.localData w).Integers := by
  rw [HasCompactPowers.pi_iff]
  exact forall_congr' fun w => HasCompactPowers.iff_mem_integers (C.unitary.localData w) (x w)

/-- A matrix lies in the integral order exactly when each of its entries, as a coefficient,
has compact powers. -/
theorem mem_order_iff_hasCompactPowers (A : C.unitary.R) :
    A ∈ C.unitary.order ↔ ∀ i j : Fin n, HasCompactPowers (fun w => A w i j : C.M) := by
  simp only [C.hasCompactPowers_iff]
  exact ⟨fun h i j w => h w i j, fun h w i j => h i j w⟩

private theorem diag_mul_of_isDiag {R : Type*} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsDiag) (j : Fin n) : (A * B) j j = A j j * B j j := by
  rw [← hA.diagonal_diag, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]

/-- The diagonal entries of a product of diagonal similitudes multiply. -/
theorem linearMatrix_mul_apply_diag (t u : C.T) (j : Fin n) :
    C.linearMatrix (t * u).val j j = C.linearMatrix t.val j j * C.linearMatrix u.val j j := by
  rw [Subgroup.coe_mul, map_mul, Units.val_mul]
  exact diag_mul_of_isDiag ((C.mem_T_iff _).mp t.property) j

theorem linearMatrix_mul_inv_apply_diag (t : C.T) (j : Fin n) (w : C.unitary.W) :
    C.linearMatrix t.val j j w * C.linearMatrix t⁻¹.val j j w = 1 := by
  have h := C.linearMatrix_mul_apply_diag t t⁻¹ j
  rw [mul_inv_cancel, Subgroup.coe_one, map_one, Units.val_one, Matrix.one_apply_eq] at h
  exact (congrFun h w).symm

theorem linearMatrix_apply_diag_ne_zero (t : C.T) (j : Fin n) (w : C.unitary.W) :
    C.linearMatrix t.val j j w ≠ 0 :=
  left_ne_zero_of_mul_eq_one (C.linearMatrix_mul_inv_apply_diag t j w)

theorem diagonalOrd_mul (t u : C.T) : C.diagonalOrd (t * u) = C.diagonalOrd t + C.diagonalOrd u := by
  funext w j
  change (C.unitary.localData w).ord (C.linearMatrix (t * u).val j j w) =
    (C.unitary.localData w).ord (C.linearMatrix t.val j j w) +
      (C.unitary.localData w).ord (C.linearMatrix u.val j j w)
  rw [C.linearMatrix_mul_apply_diag, Pi.mul_apply, LocalFieldData.ord_mul _
    (C.linearMatrix_apply_diag_ne_zero t j w) (C.linearMatrix_apply_diag_ne_zero u j w)]

theorem diagonalOrd_inv (t : C.T) : C.diagonalOrd t⁻¹ = -C.diagonalOrd t := by
  have h := C.diagonalOrd_mul t t⁻¹
  rw [mul_inv_cancel] at h
  have h1 : C.diagonalOrd 1 = 0 := by
    funext w j
    simp [diagonalOrd]
  rw [h1] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

private theorem mem_integers_and_inv_iff {K : Type*} [Field K] (T : LocalFieldData K) {x y : K}
    (hxy : x * y = 1) : x ∈ T.Integers ∧ y ∈ T.Integers ↔ T.ord x = 0 := by
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  have hint (z : K) (hz : z ≠ 0) : z ∈ T.Integers ↔ 0 ≤ T.ord z := by
    rw [← T.normalizedAbs_le_one_iff_mem_integers, T.normalizedAbs_of_ne_zero hz,
      zpow_le_one_iff_right₀ hq, neg_nonpos]
  subst hy
  rw [hint x hx, hint x⁻¹ (inv_ne_zero hx), T.ord_inv, neg_nonneg]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- A diagonal similitude lies in the hyperspecial level exactly when its diagonal entries
have order zero. -/
theorem mem_K_iff_diagonalOrd_eq_zero (t : C.T) :
    t.val ∈ C.K.subgroup ↔ C.diagonalOrd t = 0 := by
  have hdiag (s : C.T) (w : C.unitary.W) (i j : Fin n) (hij : i ≠ j) :
      (C.matrixUnit s.val).val w i j = 0 :=
    congrFun ((C.mem_T_iff _).mp s.property hij) w
  have hK : t.val ∈ C.K.subgroup ↔ (C.matrixUnit t.val).val ∈ C.unitary.order ∧
      (C.matrixUnit t⁻¹.val).val ∈ C.unitary.order := by
    rw [Subgroup.coe_inv, map_inv]
    exact Iff.rfl
  rw [hK]
  constructor
  · rintro ⟨h1, h2⟩
    funext w j
    exact (mem_integers_and_inv_iff _ (C.linearMatrix_mul_inv_apply_diag t j w)).mp
      ⟨h1 w j j, h2 w j j⟩
  · intro h
    have hj (w : C.unitary.W) (j : Fin n) :=
      (mem_integers_and_inv_iff _ (C.linearMatrix_mul_inv_apply_diag t j w)).mpr
        (congrFun (congrFun h w) j)
    refine ⟨fun w i j => ?_, fun w i j => ?_⟩
    · by_cases hij : i = j
      · subst hij
        exact (hj w i).1
      · rw [hdiag t w i j hij]
        exact zero_mem _
    · by_cases hij : i = j
      · subst hij
        exact (hj w i).2
      · rw [hdiag t⁻¹ w i j hij]
        exact zero_mem _

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The multiplier of the torus norm is the scalar norm of the multiplier. -/
theorem multiplier_torusNorm (t : D.upper.T) :
    D.base.multiplier (D.torusNorm t).val = D.scalarNorm (D.upper.multiplier t.val) := by
  let : Nontrivial D.extension.L :=
    Module.finrank_pos_iff.mp (D.cyclic.2.1.symm ▸ D.cyclic.pos)
  apply Units.ext
  apply (algebraMap F D.extension.L).injective
  have hb := congrArg (fun x : D.upper.G => (D.upper.multiplier x).val) (D.baseChange_torusNorm t)
  rw [D.norm_multiplier] at hb
  exact hb

/-- The base field acts on the upper coefficients through the scalar map. -/
abbrev upperCoefficientAlgebra : Algebra F D.upper.M :=
  (D.upper.scalar.comp (algebraMap F D.extension.L)).toAlgebra

private theorem pow_action_mem_K' {g : D.upper.G} (hg : g ∈ D.upper.K.subgroup) (d : ℕ) :
    (D.action ^ d) g ∈ D.upper.K.subgroup := by
  induction d with
  | zero => simpa only [pow_zero, MulAut.one_apply] using hg
  | succ d ih =>
    rw [pow_succ', MulAut.mul_apply]
    exact D.action_mem_K _ ih

/-- The ordered cyclic norm preserves the upper hyperspecial level. -/
theorem norm_mem_K {g : D.upper.G} (hg : g ∈ D.upper.K.subgroup) :
    D.norm g ∈ D.upper.K.subgroup := by
  change orderedNorm D.action D.degree g ∈ D.upper.K.subgroup
  induction D.degree with
  | zero => exact D.upper.K.subgroup.one_mem
  | succ d ih =>
    rw [orderedNorm_succ]
    exact D.upper.K.subgroup.mul_mem ih (D.pow_action_mem_K' hg d)

omit [NeZero n] in
private theorem matrixExtend_mem_order {A : D.base.unitary.R}
    (hA : D.matrixExtend A ∈ D.upper.unitary.order) : A ∈ D.base.unitary.order := by
  rw [D.upper.mem_order_iff_hasCompactPowers] at hA
  rw [D.base.mem_order_iff_hasCompactPowers]
  intro i j
  obtain ⟨K, hK, hk⟩ := hA i j
  refine ⟨D.coefficientExtend ⁻¹' K, D.coefficientExtend_closed.isCompact_preimage hK,
    fun k => ?_⟩
  rw [Set.mem_preimage, map_pow]
  have he : D.coefficientExtend (fun w => A w i j) = fun w => D.matrixExtend A w i j := by
    funext w
    rfl
  rw [he]
  exact hk k

/-- Scalar extension reflects membership in the hyperspecial level. -/
theorem mem_K_of_baseChange_mem_K {g : D.base.G}
    (hg : D.baseChange g ∈ D.upper.K.subgroup) : g ∈ D.base.K.subgroup := by
  have hg' : (D.upper.matrixUnit (D.baseChange g)).val ∈ D.upper.unitary.order ∧
      ((D.upper.matrixUnit (D.baseChange g))⁻¹).val ∈ D.upper.unitary.order := hg
  rw [D.baseChange_matrixUnit, ← map_inv] at hg'
  exact ⟨D.matrixExtend_mem_order hg'.1, D.matrixExtend_mem_order hg'.2⟩

/-- The torus norm maps the upper torus level into the base torus level. -/
theorem torusNorm_mem_K {t : D.upper.T} (ht : t.val ∈ D.upper.K.subgroup) :
    (D.torusNorm t).val ∈ D.base.K.subgroup := by
  apply D.mem_K_of_baseChange_mem_K
  rw [D.baseChange_torusNorm]
  exact D.norm_mem_K ht

/-- Torus points with the same diagonal orders have torus norms with the same diagonal
orders. -/
theorem diagonalOrd_torusNorm_eq {t u : D.upper.T}
    (h : D.upper.diagonalOrd t = D.upper.diagonalOrd u) :
    D.base.diagonalOrd (D.torusNorm t) = D.base.diagonalOrd (D.torusNorm u) := by
  have hs : (t⁻¹ * u).val ∈ D.upper.K.subgroup := by
    rw [D.upper.mem_K_iff_diagonalOrd_eq_zero, D.upper.diagonalOrd_mul,
      D.upper.diagonalOrd_inv, h, neg_add_cancel]
  have hn := (D.base.mem_K_iff_diagonalOrd_eq_zero _).mp (D.torusNorm_mem_K hs)
  have hu : u = t * (t⁻¹ * u) := by group
  rw [hu, map_mul, D.base.diagonalOrd_mul, hn, add_zero]

end UnramifiedSimilitudeDatum

section Chart

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

/-- The ordinary product radical has multiplier one. -/
theorem ν₀_radicalι₀ (u : D.N₀) : D.ν₀ (D.radicalι₀ u) = 1 :=
  funext fun i => (D.relative i).base.multiplier_eq_one_of_mem_N (u i).property

/-- The extension product radical has multiplier one. -/
theorem νₑ_radicalιₑ (u : D.Nₑ) : D.νₑ (D.radicalιₑ u) = 1 :=
  funext fun i => (D.relative i).upper.multiplier_eq_one_of_mem_N (u i).property

/-- The multiplier of the product torus norm is the product scalar norm of the multiplier. -/
theorem ν₀_torusNorm (t : D.Tₑ) :
    D.ν₀ (D.torusι₀ (D.torusNorm t)) = D.scalarNorm (D.νₑ (D.torusιₑ t)) :=
  funext fun i => (D.relative i).multiplier_torusNorm (t i)

/-- The product torus norm maps extension chart torus points to ordinary chart torus points. -/
theorem torusι₀_torusNorm_mem_J₀ (c : ChartMultiplierConstraint) (t : D.Tₑ)
    (ht : D.torusιₑ t ∈ D.Jₑ c) : D.torusι₀ (D.torusNorm t) ∈ D.J₀ c := by
  have hQ : D.νₑ (D.torusιₑ t) ∈ D.Qₑ c := ⟨⟨_, rfl⟩, ht⟩
  have h := D.map_scalarNorm_Qₑ_le c ⟨_, hQ, rfl⟩
  change D.ν₀ (D.torusι₀ (D.torusNorm t)) ∈ D.C₀ c
  rw [D.ν₀_torusNorm]
  exact h.2

/-- Extension torus points with the same Cartan cocharacter have product torus norms with
the same Cartan cocharacter. -/
theorem cartanOrd₀_torusNorm_eq {t u : D.Tₑ} (h : D.cartanOrdₑ t = D.cartanOrdₑ u) :
    D.cartanOrd₀ (D.torusNorm t) = D.cartanOrd₀ (D.torusNorm u) :=
  funext fun i => (D.relative i).diagonalOrd_torusNorm_eq (congrFun h i)

end SimilitudeChartDatum

end Chart
