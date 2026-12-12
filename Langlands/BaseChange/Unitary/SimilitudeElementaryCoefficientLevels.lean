import Langlands.BaseChange.Unitary.SimilitudeCyclicActionContinuity
import Langlands.BaseChange.Unitary.SimilitudeDiagonalIwahori
import Langlands.BaseChange.Unitary.SimilitudeElementaryFunctions
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel
import Langlands.Group.GL.StrictPrincipalContraction

/-! # Cyclic invariance and strict contraction of elementary congruence levels -/

noncomputable section

set_option autoImplicit false

open Filter Langlands.Conductor Langlands.Conductor.SphericalCyclicity Langlands.GeneralLinear
  Topology

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

private theorem tendsto_pow_iff_valuation_lt_one
    {k : Type*} [Field k] [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k]
    (x : k) : Tendsto (fun j : ℕ => x ^ j) atTop (𝓝 0) ↔ ValuativeRel.valuation k x < 1 := by
  let : NontriviallyNormedField k := LocalGalois.localNormedField k
  rw [tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, lt_iff_not_ge, lt_iff_not_ge]
  simpa only [map_one, norm_one] using not_congr (LocalGalois.localNormedField_le k 1 x)

private theorem valuation_le_uniformizer_of_lt_one {k : Type*} [Field k] [ValuativeRel k]
    {π : kˣ} (hπ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation k) π)
    {x : k} (hx : ValuativeRel.valuation k x < 1) :
    ValuativeRel.valuation k x ≤ ValuativeRel.valuation k (π : k) := by
  by_cases h : x = 0
  · rw [h, map_zero]
    exact zero_le
  obtain ⟨j, hj⟩ := hπ.2 x h
  have ha := zpow_right_strictAnti₀ (Iwasawa.valuation_pos (ValuativeRel.valuation k) π) hπ.1
  have hpos : 0 < j := ha.lt_iff_gt.mp (by simpa only [hj, zpow_zero] using hx)
  let vπ := ValuativeRel.valuation k (π : k)
  calc
    ValuativeRel.valuation k x = vπ ^ j := hj
    _ ≤ vπ ^ (1 : ℤ) := ha.antitone (by omega : (1 : ℤ) ≤ j)
    _ = vπ := zpow_one _

private def coefficientUniformizer {S : Type*} [CommRing S] [TopologicalSpace S]
    (C : SimilitudeModel S n) (w : C.unitary.W) : (C.unitary.B w)ˣ :=
  (Iwasawa.exists_isUniformizingElement (C.unitary.B w)).choose

omit [NeZero n] in
private theorem coefficientUniformizer_isUniformizing {S : Type*} [CommRing S] [TopologicalSpace S]
    (C : SimilitudeModel S n) (w : C.unitary.W) :
    Iwasawa.IsUniformizingElement (ValuativeRel.valuation (C.unitary.B w)) (coefficientUniformizer C w) :=
  (Iwasawa.exists_isUniformizingElement (C.unitary.B w)).choose_spec

omit [NeZero n] in
private def BoundedCoefficients {S : Type*} [CommRing S] [TopologicalSpace S]
    (C : SimilitudeModel S n) (j : ℕ) (x : C.M) : Prop :=
  ∀ w, ValuativeRel.valuation (C.unitary.B w) (x w) ≤
    ValuativeRel.valuation (C.unitary.B w) (coefficientUniformizer C w : C.unitary.B w) ^ j

omit [NeZero n] in
private theorem coefficientAction_bounded (j : ℕ) {x : E.upper.M}
    (hx : BoundedCoefficients E.upper j x) : BoundedCoefficients E.upper j (E.coefficientAction x) := by
  let π : E.upper.M := fun w => coefficientUniformizer E.upper w
  let y : E.upper.M := fun w => x w / π w ^ j
  have hy (w : E.upper.unitary.W) : y w ∈ (E.upper.unitary.localData w).Integers := by
    change ValuativeRel.valuation (E.upper.unitary.B w) (x w / π w ^ j) ≤ 1
    have hp := Iwasawa.valuation_pos (ValuativeRel.valuation (E.upper.unitary.B w))
      (coefficientUniformizer E.upper w)
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos hp _)]
    exact hx w
  have hπ : Tendsto (fun i : ℕ => π ^ i) atTop (𝓝 0) := tendsto_pi_nhds.2 fun w =>
    (tendsto_pow_iff_valuation_lt_one (π w)).2 (coefficientUniformizer_isUniformizing E.upper w).1
  have hσπ : Tendsto (fun i : ℕ => (E.coefficientAction π) ^ i) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_pow, map_zero] using E.continuous_coefficientAction.continuousAt.tendsto.comp hπ
  have he : x = π ^ j * y := by
    funext w
    change x w = π w ^ j * (x w / π w ^ j)
    have hp : π w ^ j ≠ 0 := pow_ne_zero _ (coefficientUniformizer E.upper w).ne_zero
    rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hp, mul_one]
  rw [he, map_mul, map_pow]
  intro w
  let v := ValuativeRel.valuation (E.upper.unitary.B w)
  change v ((E.coefficientAction π w) ^ j * E.coefficientAction y w) ≤ v (π w) ^ j
  rw [map_mul, map_pow]
  have hπ' : v (E.coefficientAction π w) ≤ v (π w) :=
    valuation_le_uniformizer_of_lt_one (coefficientUniformizer_isUniformizing E.upper w)
      ((tendsto_pow_iff_valuation_lt_one _).1 (tendsto_pi_nhds.1 hσπ w))
  have hy' : v (E.coefficientAction y w) ≤ 1 := E.coefficientAction_mem_integers y hy w
  exact (mul_le_mul' (pow_le_pow_left' hπ' j) hy').trans_eq (mul_one _)

private theorem mem_iff_of_mulAut_period {G : Type*} [Group G] (σ : MulAut G) {l : ℕ}
    (hl : 0 < l) (hσ : σ ^ l = 1) (P : G → Prop) (hP : ∀ x, P x → P (σ x)) (x : G) :
    P (σ x) ↔ P x := by
  refine ⟨fun hx => ?_, hP x⟩
  have hpow (d : ℕ) (y : G) (hy : P y) : P ((σ ^ d) y) := by
    induction d with
    | zero => simpa only [pow_zero, MulAut.one_apply] using hy
    | succ d ih => simpa only [pow_succ', MulAut.mul_apply] using hP _ ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have h := hpow d (σ x) hx
  rwa [← MulAut.mul_apply, ← pow_succ, hσ, MulAut.one_apply] at h

variable {d : ℕ} (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F (d + 1))

private theorem action_entry (g : D.upper.G) (w : D.upper.unitary.W) (i j : Fin (d + 1)) :
    (D.upper.toPi (D.action g) w).val i j =
      D.coefficientAction (fun v => (D.upper.toPi g v).val i j) w := by
  simp only [D.upper.toPi_val, D.action_matrixUnit]
  simpa only [pow_one] using D.ambientAction_pow_apply 1 (D.upper.matrixUnit g) w i j

private theorem principalLevel_iff_bounded (a : ℕ) (g : D.upper.G) :
    g ∈ D.upper.productPrincipalLevel a ↔
      (∀ i j, BoundedCoefficients D.upper a (fun w =>
        (D.upper.toPi g w).val i j - (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (D.upper.unitary.B w)) i j)) ∧
      (∀ i j, BoundedCoefficients D.upper a (fun w =>
        (D.upper.toPi g⁻¹ w).val i j - (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (D.upper.unitary.B w)) i j)) := by
  rw [D.upper.mem_principalLevel]
  simp only [BoundedCoefficients, map_inv, Pi.inv_apply,
    mem_principalLevelSubgroup_iff (coefficientUniformizer_isUniformizing D.upper _)]
  exact ⟨fun h => ⟨fun i j w => (h w).1 i j, fun i j w => (h w).2 i j⟩,
    fun h w => ⟨fun i j => h.1 i j w, fun i j => h.2 i j w⟩⟩

private theorem coefficientAction_one_entry (i j : Fin (d + 1)) :
    D.coefficientAction (fun w => (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (D.upper.unitary.B w)) i j) =
      fun w => (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (D.upper.unitary.B w)) i j := by
  by_cases h : i = j <;> simp only [Matrix.one_apply, h, ite_true, ite_false]
  · exact map_one _
  · exact map_zero _

/-- The cyclic action preserves and reflects all principal congruence levels. -/
theorem UnramifiedSimilitudeDatum.action_mem_principalLevel_iff (a : ℕ) (g : D.upper.G) :
    D.action g ∈ D.upper.productPrincipalLevel a ↔ g ∈ D.upper.productPrincipalLevel a := by
  apply mem_iff_of_mulAut_period D.action D.cyclic.pos D.action_period
  intro x hx
  have hentry (y : D.upper.G) (i j : Fin (d + 1)) :
      (fun w => (D.upper.toPi (D.action y) w).val i j -
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (D.upper.unitary.B w)) i j) =
      D.coefficientAction (fun w => (D.upper.toPi y w).val i j -
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (D.upper.unitary.B w)) i j) := by
    rw [show (fun w => (D.upper.toPi y w).val i j -
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (D.upper.unitary.B w)) i j) =
      (fun w => (D.upper.toPi y w).val i j) -
        (fun w => (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (D.upper.unitary.B w)) i j) from rfl,
      map_sub, coefficientAction_one_entry D]
    exact funext fun w => congrArg (· - _) (action_entry D y w i j)
  rw [principalLevel_iff_bounded D] at hx ⊢
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [hentry x i j]
    exact coefficientAction_bounded D a (hx.1 i j)
  · rw [← map_inv, hentry x⁻¹ i j]
    exact coefficientAction_bounded D a (hx.2 i j)

/-- The cyclic action preserves and reflects membership in the diagonal torus. -/
theorem UnramifiedSimilitudeDatum.action_mem_torus_iff (g : D.upper.G) :
    D.action g ∈ D.upper.T ↔ g ∈ D.upper.T := by
  apply mem_iff_of_mulAut_period D.action D.cyclic.pos D.action_period
  intro x hx
  rw [D.upper.mem_T_iff_toPi] at hx ⊢
  intro w i j hij
  rw [action_entry D, show (fun v => (D.upper.toPi x v).val i j) = 0 from
    funext fun v => hx v hij, map_zero]
  rfl

/-- The cyclic action preserves and reflects membership in the lower radical. -/
theorem UnramifiedSimilitudeDatum.action_mem_oppositeRadical_iff (g : D.upper.G) :
    D.action g ∈ D.upper.oppositeRadical ↔ g ∈ D.upper.oppositeRadical := by
  apply mem_iff_of_mulAut_period D.action D.cyclic.pos D.action_period
  intro x hx
  rw [D.upper.mem_oppositeRadical_iff_toPi, Subgroup.mem_pi] at hx ⊢
  have h w := (mem_lowerUnipotent_iff _ _ _).1 (hx w trivial)
  intro w _
  rw [mem_lowerUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change (D.upper.toPi (D.action x) w).val i j = 0
    rw [action_entry D, show (fun v => (D.upper.toPi x v).val i j) = 0 from
      funext fun v => (h v).1 i j hij, map_zero]
    rfl
  · change (D.upper.toPi (D.action x) w).val i i = 1
    rw [action_entry D, show (fun v => (D.upper.toPi x v).val i i) = 1 from
      funext fun v => (h v).2 i, map_one]
    rfl

/-- The cyclic action preserves and reflects the level of diagonal reduction. -/
theorem UnramifiedSimilitudeDatum.action_mem_diagonalCongruence_iff (g : D.upper.G) :
    D.action g ∈ D.upper.diagonalCongruence ↔ g ∈ D.upper.diagonalCongruence := by
  apply mem_iff_of_mulAut_period D.action D.cyclic.pos D.action_period
  intro x hx
  obtain ⟨l, hl, m, hm, u, hu, he⟩ := D.upper.exists_diagonalFiltration_factors 0 hx
  change l ∈ D.upper.diagonalCongruence ⊓ D.upper.oppositeRadical at hl
  change m ∈ D.upper.diagonalCongruence ⊓ D.upper.T at hm
  change u ∈ D.upper.diagonalCongruence ⊓ D.upper.N at hu
  rw [D.upper.diagonalCongruence_inf_lower] at hl
  rw [D.upper.diagonalCongruence_inf_torus] at hm
  rw [D.upper.diagonalCongruence_inf_upper] at hu
  have hl' := D.upper.principalLevel_one_le_diagonalCongruence ((D.action_mem_principalLevel_iff 1 l).2 hl.1)
  have hu' := D.upper.principalLevel_one_le_diagonalCongruence ((D.action_mem_principalLevel_iff 1 u).2 hu.1)
  have hm' : D.action m ∈ D.upper.diagonalCongruence ⊓ D.upper.T := by
    rw [D.upper.diagonalCongruence_inf_torus]
    exact ⟨D.action_mem_K m hm.1, (D.action_mem_torus_iff m).2 hm.2⟩
  rw [he, map_mul, map_mul]
  exact D.upper.diagonalCongruence.mul_mem (D.upper.diagonalCongruence.mul_mem hl' hm'.1) hu'

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {d : ℕ}
  (C : SimilitudeModel S (d + 1)) {π : Sˣ} (p : C.PositiveElementaryParameter π)

private def componentUnit (w : C.unitary.W) : (C.unitary.B w)ˣ :=
  Units.map ((Pi.evalRingHom _ w).comp C.scalar).toMonoidHom π

private theorem toPi_elementaryParameter (w : C.unitary.W) :
    C.toPi p.t.val w = Iwasawa.torus (componentUnit C (π := π) w) (p.weight w) := by
  have hdiag := (C.mem_T_iff_toPi _).1 p.t.property w
  have hmap (i : Fin (d + 1)) : ((componentUnit C (π := π) w ^ p.weight w i : _) : C.unitary.B w) =
      C.scalar ((π ^ p.weight w i : Sˣ) : S) w := by
    rw [componentUnit, ← map_zpow]
    rfl
  apply Units.ext
  rw [Iwasawa.torus_val]
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, hmap]
    exact p.diagonal w i
  · rw [Matrix.diagonal_apply_ne _ hij, hdiag hij]

private theorem component_ratio_lt_one (w : C.unitary.W)
    (hπ : ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1)
    (hp : StrictAnti (p.weight w)) {i j : Fin (d + 1)} (hij : i < j) :
    ValuativeRel.valuation (C.unitary.B w)
      ((componentUnit C (π := π) w ^ p.weight w i *
        (componentUnit C (π := π) w ^ p.weight w j)⁻¹ : (C.unitary.B w)ˣ) : C.unitary.B w) < 1 := by
  let u := componentUnit C (π := π) w
  let v := ValuativeRel.valuation (C.unitary.B w)
  change v ((u ^ p.weight w i * (u ^ p.weight w j)⁻¹ : (C.unitary.B w)ˣ) : C.unitary.B w) < 1
  rw [← zpow_sub, Units.val_zpow_eq_zpow_val, map_zpow₀]
  have h := (zpow_right_strictAnti₀ (Iwasawa.valuation_pos v u) hπ) (sub_pos.mpr (hp hij))
  simpa only [zpow_zero] using h

/-- Strict upper conjugation raises the principal level on the upper radical. -/
theorem elementary_upper_mem_principalLevel_succ
    (hπ : ∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1)
    (hp : ∀ w, StrictAnti (p.weight w)) {a : ℕ} {x : C.G}
    (hx : x ∈ C.productPrincipalLevel a ⊓ C.N) :
    p.t.val * x * p.t.val⁻¹ ∈ C.productPrincipalLevel (a + 1) := by
  rw [C.mem_principalLevel]
  intro w
  have hN := (Subgroup.mem_pi _).1 ((C.mem_N_iff_toPi_mem_piUpper x).1 hx.2) w trivial
  rw [← BlockShape.singletons_unipotentSubgroup] at hN
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, toPi_elementaryParameter C p,
    torus_eq_blockScalar]
  exact (BlockShape.singletons (d + 1)).upper_conj_mem_principalLevel_succ
    (coefficientUniformizer_isUniformizing C w) _
    (fun _ _ hij => valuation_le_uniformizer_of_lt_one (coefficientUniformizer_isUniformizing C w)
      (component_ratio_lt_one C p w (hπ w) (hp w) hij))
    ⟨(C.mem_principalLevel a x).1 hx.1 w, hN⟩

/-- Strict inverse conjugation raises the principal level on the lower radical. -/
theorem elementary_lower_mem_principalLevel_succ
    (hπ : ∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1)
    (hp : ∀ w, StrictAnti (p.weight w)) {a : ℕ} {x : C.G}
    (hx : x ∈ C.productPrincipalLevel a ⊓ C.oppositeRadical) :
    p.t.val⁻¹ * x * p.t.val ∈ C.productPrincipalLevel (a + 1) := by
  rw [C.mem_principalLevel]
  intro w
  have hN := (Subgroup.mem_pi _).1 ((C.mem_oppositeRadical_iff_toPi x).1 hx.2) w trivial
  rw [← singleton_opposite_eq_lower] at hN
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, toPi_elementaryParameter C p,
    torus_eq_blockScalar]
  exact (BlockShape.singletons (d + 1)).lower_inv_conj_mem_principalLevel_succ
    (coefficientUniformizer_isUniformizing C w) _
    (fun _ _ hij => valuation_le_uniformizer_of_lt_one (coefficientUniformizer_isUniformizing C w)
      (component_ratio_lt_one C p w (hπ w) (hp w) hij))
    ⟨(C.mem_principalLevel a x).1 hx.1 w, hN⟩

/-- Repeated strict conjugation of an upper unitriangular element tends to the identity. -/
theorem tendsto_elementary_upper_conj_pow [IsTopologicalRing S] [T2Space S]
    (hπ : ∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1)
    (hp : ∀ w, StrictAnti (p.weight w)) {x : C.G} (hx : x ∈ C.N) :
    Tendsto (fun j : ℕ => p.t.val ^ j * x * (p.t.val ^ j)⁻¹) atTop (𝓝 1) := by
  have hval {y : C.G} (hy : y ∈ C.N) (w : C.unitary.W) :
      Tendsto (fun j : ℕ => (C.toPi (p.t.val ^ j * y * (p.t.val ^ j)⁻¹) w).val)
        atTop (𝓝 1) := by
    let k := C.unitary.B w
    let a : Fin (d + 1) → kˣ := fun i => componentUnit C (π := π) w ^ p.weight w i
    let Y := C.toPi y w
    have hY : (∀ i j, j < i → Y.val i j = 0) ∧ (∀ i, Y.val i i = 1) :=
      (mem_upperUnipotent_iff _ _ _).1
      ((Subgroup.mem_pi _).1 ((C.mem_N_iff_toPi_mem_piUpper y).1 hy) w trivial)
    apply tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have he (m : ℕ) :
        (C.toPi (p.t.val ^ m * y * (p.t.val ^ m)⁻¹) w).val i j =
          ((a i * (a j)⁻¹ : kˣ) : k) ^ m * Y.val i j := by
      simp only [map_mul, map_inv, map_pow, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply,
        toPi_elementaryParameter C p, Iwasawa.torus]
      change (Iwasawa.diagonalUnits a ^ m * Y * (Iwasawa.diagonalUnits a ^ m)⁻¹).val i j = _
      rw [← map_pow, ← map_inv, Iwasawa.diagonalUnits_mul_mul_apply]
      simp only [Pi.pow_apply, Pi.inv_apply, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        Units.val_mul, mul_pow, inv_pow]
      ac_rfl
    simp only [he]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [Matrix.one_apply_ne hij.ne]
      simpa only [zero_mul] using
        ((tendsto_pow_iff_valuation_lt_one _).2 (component_ratio_lt_one C p w (hπ w) (hp w) hij))
          |>.mul_const (Y.val i j)
    · simp only [mul_inv_cancel, Units.val_one, one_pow, one_mul, Matrix.one_apply_eq, hY.2,
        tendsto_const_nhds]
    · simp only [Matrix.one_apply_ne hji.ne', hY.1 i j hji, mul_zero, tendsto_const_nhds]
  rw [C.isClosedEmbedding_toPi.isInducing.tendsto_nhds_iff, map_one]
  refine tendsto_pi_nhds.2 fun w => ?_
  rw [Pi.one_apply, Units.isInducing_embedProduct.tendsto_nhds_iff]
  have hInv (j : ℕ) :
      (C.toPi (p.t.val ^ j * x * (p.t.val ^ j)⁻¹) w)⁻¹ =
        C.toPi (p.t.val ^ j * x⁻¹ * (p.t.val ^ j)⁻¹) w := by
    have he : (p.t.val ^ j * x * (p.t.val ^ j)⁻¹)⁻¹ =
        p.t.val ^ j * x⁻¹ * (p.t.val ^ j)⁻¹ := by group
    rw [← he, map_inv, Pi.inv_apply]
  exact (hval hx w).prodMk_nhds (by
    simpa only [Function.comp_def, hInv, Units.val_one, inv_one] using
      MulOpposite.continuous_op.continuousAt.tendsto.comp (hval (C.N.inv_mem hx) w))

end SimilitudeModel

omit [CharZero F] in
private theorem valuation_uniformizer_lt_one {π : Fˣ}
    (hπ : (LocalFieldData.ofInstances F).ord (π : F) = 1) :
    ValuativeRel.valuation F (π : F) < 1 := by
  let D := LocalFieldData.ofInstances F
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  change -WithZero.log (D.discreteValuation (π : F)) = 1 at hπ
  have hlog : WithZero.log (D.discreteValuation (π : F)) = -1 := by omega
  apply e.strictMono.lt_iff_lt.1
  rw [map_one]
  change D.discreteValuation (π : F) < 1
  rw [← WithZero.exp_log (D.discreteValuation.ne_zero_iff.mpr π.ne_zero),
    hlog, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  decide

omit [CharZero F] in
private theorem valuation_ringHom_lt_one {k : Type*} [Field k] [TopologicalSpace k]
    [ValuativeRel k] [IsNonarchimedeanLocalField k] (f : F →+* k) (hf : Continuous f)
    {π : Fˣ} (hπ : (LocalFieldData.ofInstances F).ord (π : F) = 1) :
    ValuativeRel.valuation k (f (π : F)) < 1 := by
  apply (tendsto_pow_iff_valuation_lt_one _).1
  simpa only [Function.comp_def, map_pow, map_zero] using
    hf.continuousAt.tendsto.comp
      ((tendsto_pow_iff_valuation_lt_one _).2 (valuation_uniformizer_lt_one hπ))

/-- The elementary uniformizer contracts in each base coefficient field. -/
theorem SimilitudeElementaryParameter.base_scalar_lt_one (p : SimilitudeElementaryParameter D)
    (w : D.base.unitary.W) :
    ValuativeRel.valuation (D.base.unitary.B w) (D.base.scalar (p.uniformizer : F) w) < 1 :=
  valuation_ringHom_lt_one ((Pi.evalRingHom _ w).comp D.base.scalar)
    ((continuous_apply w).comp D.base.scalar_closedEmbedding.continuous) p.ord_uniformizer

/-- The elementary uniformizer contracts in each upper coefficient field. -/
theorem SimilitudeElementaryParameter.upper_scalar_lt_one (p : SimilitudeElementaryParameter D)
    (w : D.upper.unitary.W) :
    ValuativeRel.valuation (D.upper.unitary.B w)
      (D.upper.scalar (algebraMap F D.extension.L (p.uniformizer : F)) w) < 1 :=
  valuation_ringHom_lt_one ((Pi.evalRingHom _ w).comp D.upperScalarHom)
    ((continuous_apply w).comp D.continuous_upperScalarHom) p.ord_uniformizer

end Langlands.BaseChange.Unitary
