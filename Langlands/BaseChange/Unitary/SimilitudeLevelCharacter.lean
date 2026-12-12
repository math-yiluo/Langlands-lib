import Langlands.BaseChange.Unitary.SimilitudeLevelLevi
import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility
import Langlands.Representation.Aubert.General.StandardLeviJacquetFiniteLength
import Mathlib.Algebra.Category.Grp.Injective

/-! # Characters of standard Levi subgroups with a prescribed absolute value on the torus

See `SimilitudeLevelCharacter.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl Langlands.GeneralLinear

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-! ### The multiplier relation between conjugate diagonal entries -/

/-- The orders of conjugate diagonal entries of a diagonal similitude add up to the order of the
multiplier in the component. -/
theorem diagonalOrd_add_bar (t : C.T) (x : C.unitary.W) (i : Fin n) :
    C.diagonalOrd t x i + C.diagonalOrd t (C.unitary.bar x) i.rev =
      -(C.unitary.localData x).ord (C.scalar (((C.multiplier (t : C.G))⁻¹ : Sˣ) : S) x) := by
  have h : (C.twistPi (C.toPi t) x).val i i =
      ((MulEquiv.piUnits (Langlands.Shimura.AlgebraInvolution.scalarUnits (A := C.unitary.R)
        (C.multiplier (t : C.G))⁻¹) * C.toPi t) x).val i i := by
    rw [C.twistPi_toPi]
  rw [C.twistPi_entry, C.scalarUnits_mul_entry] at h
  have hs : C.scalar (((C.multiplier (t : C.G))⁻¹ : Sˣ) : S) x ≠ 0 :=
    ((((C.multiplier (t : C.G))⁻¹).isUnit.map C.scalar).map
      (Pi.evalMonoidHom (fun x => C.unitary.B x) x)).ne_zero
  have hinv : ((C.toPi (t : C.G) (C.unitary.bar x))⁻¹).val i.rev i.rev =
      (C.toPi ((t⁻¹ : C.T) : C.G) (C.unitary.bar x)).val i.rev i.rev := by
    rw [Subgroup.coe_inv, map_inv, Pi.inv_apply]
  rw [hinv] at h
  have hord := congrArg (C.unitary.localData x).ord h
  rw [C.ord_c, LocalFieldData.ord_mul _ hs (C.toPi_diag_ne_zero t x i)] at hord
  have hi := C.diagonalOrd_inv_apply t (C.unitary.bar x) i.rev
  rw [C.diagonalOrd_eq_ord, C.diagonalOrd_eq_ord] at hi
  rw [C.diagonalOrd_eq_ord t x i, C.diagonalOrd_eq_ord t (C.unitary.bar x) i.rev]
  linarith

section Chart

variable [IsTopologicalRing S] [T2Space S] [NeZero n] {G : Type*} [Group G] [TopologicalSpace G]

namespace TorusChart

variable {C} {B : PrincipalSeries.BorelData G} (X : C.TorusChart B)
  (Tc : PrincipalSeries.TorusCoordinates B)

/-- The sum of the lattice orders at a position and at its conjugate position depends only on
the component. -/
theorem latticeOrd_add_indexConj (τ : Tc.Lattice) (w : C.unitary.W) (i j : Fin n) :
    X.latticeOrd Tc w i τ + X.latticeOrd Tc (C.unitary.bar w) i.rev τ =
      X.latticeOrd Tc w j τ + X.latticeOrd Tc (C.unitary.bar w) j.rev τ := by
  simp only [latticeOrd_apply, C.diagonalOrd_add_bar]

end TorusChart

namespace MatrixChart

variable {C} {B : PrincipalSeries.BorelData G} (M : C.MatrixChart B)
  (Tc : PrincipalSeries.TorusCoordinates B)

/-- An additive map from integer families on a finite set to the reals is determined by its
values on the indicator families. -/
private theorem addMonoidHom_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℤ) →+ ℝ) (v : ι → ℤ) : ψ v = ∑ s, (v s : ℝ) * ψ (Pi.single s 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show Pi.single s (v s) = v s • (Pi.single s 1 : ι → ℤ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_zsmul, zsmul_eq_mul]

/-- The absolute-value parameter of an unramified character is a combination of the lattice
orders whose coefficient at a position is half the parameter of the position plus a constant
depending only on the component. -/
theorem exists_mu_eq_sum [Fintype C.unitary.W] (χ : B.UnramifiedCharacter) :
    ∃ κ : C.unitary.W → ℝ, ∀ τ : Tc.Lattice,
      Tc.mu χ τ = ∑ y : C.unitary.W × Fin n,
        (M.lambda Tc χ y / 2 + κ y.1) * (M.latticeOrd Tc y.1 y.2 τ : ℝ) := by
  classical
  set d : C.unitary.W × Fin n → Tc.Lattice →+ ℤ := fun y => M.latticeOrd Tc y.1 y.2 with hd
  let m : Tc.Lattice →+ (C.unitary.W → ℤ) :=
    AddMonoidHom.pi fun s => d (s, 0) + d (C.indexConj (s, 0))
  have hm (τ : Tc.Lattice) (y : C.unitary.W × Fin n) :
      d y τ + d (C.indexConj y) τ = m τ y.1 :=
    M.latticeOrd_add_indexConj Tc τ y.1 y.2 0
  let g : Tc.Lattice →+ ℝ :=
    Tc.muHom χ - ∑ y, (M.lambda Tc χ y / 2) • (Int.castAddHom ℝ).comp (d y)
  have hg (τ : Tc.Lattice) :
      g τ = Tc.mu χ τ - ∑ y, M.lambda Tc χ y / 2 * (d y τ : ℝ) := by
    simp only [g, AddMonoidHom.sub_apply, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, Int.coe_castAddHom, smul_eq_mul,
      Tc.muHom_apply]
  have hker : m.ker ≤ g.ker := by
    intro τ hτ
    rw [AddMonoidHom.mem_ker] at hτ ⊢
    have hv (y : C.unitary.W × Fin n) : d (C.indexConj y) τ = -d y τ := by
      have h := hm τ y
      rw [hτ, Pi.zero_apply] at h
      omega
    have h2 : (2 : ℤ) • τ = ∑ y, d y τ • M.basisVector Tc y := by
      apply M.latticeOrd_injective Tc
      intro w i
      rw [map_zsmul, map_sum]
      simp only [map_zsmul, M.latticeOrd_basisVector, smul_eq_mul, mul_sub, mul_ite, mul_one,
        mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have h := hv (w, i)
      simp only [hd, indexConj] at h ⊢
      rw [h]
      ring
    have hmu : (2 : ℤ) • Tc.muHom χ τ = ∑ y, d y τ • Tc.muHom χ (M.basisVector Tc y) := by
      rw [← map_zsmul, h2, map_sum]
      simp only [map_zsmul]
    simp only [Tc.muHom_apply, zsmul_eq_mul] at hmu
    rw [hg, sub_eq_zero]
    have : Tc.mu χ τ = (∑ y, (d y τ : ℝ) * Tc.mu χ (M.basisVector Tc y)) / 2 := by
      rw [← hmu]
      push_cast
      ring
    rw [this, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lambda]
    ring
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift m) (QuotientAddGroup.kerLift_injective m)
    (QuotientAddGroup.lift m.ker g hker)
  have hgψ (τ : Tc.Lattice) : g τ = ψ (m τ) := by
    have h := DFunLike.congr_fun hψ (τ : Tc.Lattice ⧸ m.ker)
    rw [AddMonoidHom.comp_apply, QuotientAddGroup.kerLift_mk, QuotientAddGroup.lift_mk] at h
    exact h.symm
  set κ' : C.unitary.W → ℝ := fun s => ψ (Pi.single s 1) with hκ'
  refine ⟨fun s => (κ' s + κ' (C.unitary.bar s)) / n, fun τ => ?_⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmain : Tc.mu χ τ = ∑ y, M.lambda Tc χ y / 2 * (d y τ : ℝ) + ∑ s, (m τ s : ℝ) * κ' s := by
    rw [← addMonoidHom_pi_apply, ← hgψ, hg]
    ring
  -- reindex the conjugate half of the sum
  have hconj : ∑ y : C.unitary.W × Fin n, κ' (C.unitary.bar y.1) * (d y τ : ℝ) =
      ∑ y : C.unitary.W × Fin n, κ' y.1 * (d (C.indexConj y) τ : ℝ) := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ C.indexConj_indexConj)
      (fun y => κ' y.1 * (d (C.indexConj y) τ : ℝ))]
    refine Finset.sum_congr rfl fun y _ => ?_
    change _ = κ' (C.indexConj y).1 * (d (C.indexConj (C.indexConj y)) τ : ℝ)
    rw [C.indexConj_indexConj]
    rfl
  have hsum : ∑ y : C.unitary.W × Fin n, κ' y.1 * ((d y τ : ℝ) + (d (C.indexConj y) τ : ℝ)) =
      n * ∑ s, (m τ s : ℝ) * κ' s := by
    simp only [← Int.cast_add, hm, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hmain]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  have : ∑ y : C.unitary.W × Fin n, (κ' y.1 + κ' (C.unitary.bar y.1)) / n * (d y τ : ℝ) =
      (∑ y : C.unitary.W × Fin n, κ' y.1 * (d y τ : ℝ) +
        ∑ y : C.unitary.W × Fin n, κ' (C.unitary.bar y.1) * (d y τ : ℝ)) / n := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [this, hconj, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  rw [hsum]
  field_simp

/-- The absolute value of an unramified character on the torus is `exp (log q ∑ c_y ord_y)` for
coefficients `c` that agree at positions of a component with the same parameter. -/
theorem exists_norm_eq_exp [Fintype C.unitary.W] (χ : B.UnramifiedCharacter) :
    ∃ c : C.unitary.W × Fin n → ℝ,
      (∀ w (x y : Fin n), M.lambda Tc χ (w, x) = M.lambda Tc χ (w, y) → c (w, x) = c (w, y)) ∧
      ∀ s : B.borel.M, ‖(χ.toMonoidHom s : ℂ)‖ = Real.exp (Real.log (Tc.q : ℝ) *
        ∑ y : C.unitary.W × Fin n, c y * (C.diagonalOrd (M.incl s) y.1 y.2 : ℝ)) := by
  obtain ⟨κ, hκ⟩ := M.exists_mu_eq_sum Tc χ
  refine ⟨fun y => M.lambda Tc χ y / 2 + κ y.1, fun w x y h => by simp only [h], fun s => ?_⟩
  have hq : (1 : ℝ) < Tc.q := by exact_mod_cast Tc.one_lt_q
  have hlog : Real.log (Tc.q : ℝ) ≠ 0 := (Real.log_pos hq).ne'
  have hpos : 0 < ‖(χ.toMonoidHom s : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hmu := Tc.mu_toAdd_valuation χ s
  rw [hκ] at hmu
  simp only [M.latticeOrd_valuation Tc s] at hmu
  rw [hmu, mul_div_cancel₀ _ hlog, Real.exp_log hpos]

end MatrixChart

end Chart

/-! ### Block determinants on standard Levi subgroups -/

section BlockDet

variable (P : StandardLeviShape C.unitary)

/-- The component at `w` of an element of a standard Levi subgroup, as a block diagonal
matrix. -/
def blockComponent (w : C.unitary.W) :
    C.standardLevi P →* (P.blocks w).leviSubgroup (C.unitary.B w) :=
  MonoidHom.codRestrict ((Pi.evalMonoidHom (fun w => GeneralLinear n (C.unitary.B w)) w).comp
    (C.toPi.comp (C.standardLevi P).subtype)) _ fun g => (C.mem_standardLevi_iff P g).mp g.2 w

/-- The determinant of a diagonal block of a component of an element of a standard Levi
subgroup. -/
def blockDet (w : C.unitary.W) (β : Fin (P.blocks w).length) :
    C.standardLevi P →* (C.unitary.B w)ˣ :=
  GeneralLinear.determinant.comp ((Pi.evalMonoidHom _ β).comp
    (((P.blocks w).leviEquiv (C.unitary.B w)).symm.toMonoidHom.comp (C.blockComponent P w)))

theorem val_blockDet (w : C.unitary.W) (β : Fin (P.blocks w).length) (g : C.standardLevi P) :
    (C.blockDet P w β g : C.unitary.B w) =
      ((C.toPi (g : C.G) w).val.submatrix ((P.blocks w).index β)
        ((P.blocks w).index β)).det :=
  rfl

/-- The order of the determinant of a diagonal block. -/
def blockOrd (w : C.unitary.W) (β : Fin (P.blocks w).length) (g : C.standardLevi P) : ℤ :=
  (C.unitary.localData w).ord (C.blockDet P w β g : C.unitary.B w)

theorem blockOrd_mul (w : C.unitary.W) (β : Fin (P.blocks w).length) (g h : C.standardLevi P) :
    C.blockOrd P w β (g * h) = C.blockOrd P w β g + C.blockOrd P w β h := by
  rw [blockOrd, map_mul, Units.val_mul, LocalFieldData.ord_mul _ (Units.ne_zero _)
    (Units.ne_zero _)]
  rfl

theorem blockOrd_one (w : C.unitary.W) (β : Fin (P.blocks w).length) :
    C.blockOrd P w β 1 = 0 := by
  rw [blockOrd, map_one, Units.val_one, LocalFieldData.ord_one]

/-- The first coordinate of a block. -/
def blockStart (w : C.unitary.W) (β : Fin (P.blocks w).length) : Fin n :=
  (P.blocks w).index β ⟨0, (P.blocks w).positive β⟩

/-- The exponent `∑_w ∑_β c_{w, β} ord (det g_{w, β})` of a family of coefficients. -/
def levelExponent (c : C.unitary.W × Fin n → ℝ) [Fintype C.unitary.W] (g : C.standardLevi P) :
    ℝ :=
  ∑ w, ∑ β : Fin (P.blocks w).length, c (w, C.blockStart P w β) * (C.blockOrd P w β g : ℝ)

theorem levelExponent_mul (c : C.unitary.W × Fin n → ℝ) [Fintype C.unitary.W]
    (g h : C.standardLevi P) :
    C.levelExponent P c (g * h) = C.levelExponent P c g + C.levelExponent P c h := by
  simp only [levelExponent, blockOrd_mul, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem levelExponent_one (c : C.unitary.W × Fin n → ℝ) [Fintype C.unitary.W] :
    C.levelExponent P c 1 = 0 := by
  simp only [levelExponent, blockOrd_one, Int.cast_zero, mul_zero, Finset.sum_const_zero]

/-- The character `g ↦ exp (a ∑_w ∑_β c_{w, β} ord (det g_{w, β}))` of a standard Levi
subgroup. -/
def levelCharacter (a : ℝ) (c : C.unitary.W × Fin n → ℝ) [Fintype C.unitary.W] :
    C.standardLevi P →* ℂˣ where
  toFun g := Units.mk0 ((Real.exp (a * C.levelExponent P c g) : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  map_one' := by
    ext
    simp only [levelExponent_one, mul_zero, Real.exp_zero, Complex.ofReal_one, Units.val_mk0,
      Units.val_one]
  map_mul' g h := by
    ext
    simp only [levelExponent_mul, mul_add, Real.exp_add, Complex.ofReal_mul, Units.val_mk0,
      Units.val_mul]

theorem norm_levelCharacter (a : ℝ) (c : C.unitary.W × Fin n → ℝ) [Fintype C.unitary.W]
    (g : C.standardLevi P) :
    ‖(C.levelCharacter P a c g : ℂ)‖ = Real.exp (a * C.levelExponent P c g) := by
  change ‖((Real.exp (a * C.levelExponent P c g) : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem ord_prod_of_ne_zero {K : Type*} [Field K] (T : LocalFieldData K) {ι : Type*}
    (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ≠ 0) :
    T.ord (∏ i ∈ s, f i) = ∑ i ∈ s, T.ord (f i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, T.ord_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      T.ord_mul (hf a) (Finset.prod_ne_zero_iff.mpr fun i _ => hf i), ih]

private theorem det_mem_integers {K : Type*} [Field K] (T : LocalFieldData K) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (hA : ∀ i j, A i j ∈ T.Integers) : A.det ∈ T.Integers := by
  rw [Matrix.det_apply]
  refine Subring.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun i _ => hA _ _) _

/-- On a diagonal similitude, the order of a block determinant is the sum of the diagonal
orders in the block. -/
theorem blockOrd_of_mem_T (w : C.unitary.W) (β : Fin (P.blocks w).length)
    (g : C.standardLevi P) (hg : (g : C.G) ∈ C.T) :
    C.blockOrd P w β g = ∑ a, C.diagonalOrd ⟨g, hg⟩ w ((P.blocks w).index β a) := by
  have hdiag : Matrix.IsDiag (C.toPi (g : C.G) w).val := (C.mem_T_iff_toPi _).mp hg w
  have hsub : (C.toPi (g : C.G) w).val.submatrix ((P.blocks w).index β)
      ((P.blocks w).index β) = Matrix.diagonal fun a =>
        (C.toPi (g : C.G) w).val ((P.blocks w).index β a) ((P.blocks w).index β a) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
    · rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hab]
      exact hdiag fun h => hab (((P.blocks w).index β).injective h)
  rw [blockOrd, val_blockDet, hsub, Matrix.det_diagonal,
    ord_prod_of_ne_zero _ _ _ fun a => C.toPi_diag_ne_zero ⟨g, hg⟩ w _]
  exact Finset.sum_congr rfl fun a _ => (C.diagonalOrd_eq_ord _ _ _).symm

/-- On a diagonal similitude, the exponent of coefficients constant on the blocks is the
corresponding combination of the diagonal orders. -/
theorem levelExponent_of_mem_T [Fintype C.unitary.W] (c : C.unitary.W × Fin n → ℝ)
    (hc : ∀ w (a b : Fin n), (P.blocks w).coordinateBlock a = (P.blocks w).coordinateBlock b →
      c (w, a) = c (w, b))
    (g : C.standardLevi P) (hg : (g : C.G) ∈ C.T) :
    C.levelExponent P c g =
      ∑ y : C.unitary.W × Fin n, c y * (C.diagonalOrd ⟨g, hg⟩ y.1 y.2 : ℝ) := by
  rw [levelExponent, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [C.blockOrd_of_mem_T P w _ g hg, Int.cast_sum, Finset.mul_sum]
  rw [← (P.blocks w).indexEquiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hc w (C.blockStart P w β) ((P.blocks w).indexEquiv ⟨β, a⟩) (by
    change ((P.blocks w).indexEquiv.symm
        ((P.blocks w).indexEquiv ⟨β, ⟨0, (P.blocks w).positive β⟩⟩)).1 =
      ((P.blocks w).indexEquiv.symm ((P.blocks w).indexEquiv ⟨β, a⟩)).1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])]
  rfl

/-- Block determinants are trivial on the upper unipotent similitudes. -/
theorem blockDet_eq_one_of_mem_N (w : C.unitary.W) (β : Fin (P.blocks w).length)
    (g : C.standardLevi P) (hg : (g : C.G) ∈ C.N) : C.blockDet P w β g = 1 := by
  have hu : C.toPi (g : C.G) w ∈ upperUnipotent n (C.unitary.B w) :=
    (Subgroup.mem_pi _).mp ((C.mem_N_iff_toPi_mem_piUpper _).mp hg) w (Set.mem_univ w)
  rw [mem_upperUnipotent_iff] at hu
  apply Units.ext
  rw [val_blockDet, Units.val_one, Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun a _ => hu.2 _
  · intro a b hba
    apply hu.1
    change ((P.blocks w).indexEquiv ⟨β, b⟩ : ℕ) < (P.blocks w).indexEquiv ⟨β, a⟩
    rw [BlockShape.val_indexEquiv_eq, BlockShape.val_indexEquiv_eq]
    exact Nat.add_lt_add_left hba _

/-- Block determinants have order zero on the hyperspecial level. -/
theorem blockOrd_eq_zero_of_mem_K [IsTopologicalRing S] [T2Space S] [NeZero n] (w : C.unitary.W)
    (β : Fin (P.blocks w).length)
    (g : C.standardLevi P) (hg : (g : C.G) ∈ C.K.subgroup) : C.blockOrd P w β g = 0 := by
  have hint (h : C.standardLevi P) (hh : (h : C.G) ∈ C.K.subgroup) :
      (C.blockDet P w β h : C.unitary.B w) ∈ (C.unitary.localData w).Integers := by
    rw [val_blockDet]
    exact det_mem_integers _ _ fun a b => hh.1 w _ _
  have hmul : (C.blockDet P w β g : C.unitary.B w) * (C.blockDet P w β g⁻¹ : C.unitary.B w) =
      1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  exact (mem_integers_and_inv_iff _ hmul).mp ⟨hint g hg, hint g⁻¹ (C.K.subgroup.inv_mem hg)⟩

theorem levelCharacter_eq_one [Fintype C.unitary.W] (a : ℝ)
    (c : C.unitary.W × Fin n → ℝ) (x : C.standardLevi P) (hx : ∀ w β, C.blockOrd P w β x = 0) :
    C.levelCharacter P a c x = 1 := by
  have h0 : C.levelExponent P c x = 0 := by
    simp only [levelExponent, hx, Int.cast_zero, mul_zero, Finset.sum_const_zero]
  apply Units.ext
  change ((Real.exp (a * C.levelExponent P c x) : ℝ) : ℂ) = 1
  rw [h0, mul_zero, Real.exp_zero, Complex.ofReal_one]

end BlockDet

/-! ### Irreducibility of the principal series of a standard Levi subgroup -/

section Irreducible

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- The half modulus of the radical of a standard parabolic subgroup, as a character of its
standard Levi subgroup. -/
abbrev leviHalfModulus (P : StandardLeviShape C.unitary) : C.standardLevi P →* ℂˣ :=
  HaarModulus.closedHalfCharacter (C.standardRadical P) (C.isClosed_standardRadical P)
    (C.standardLevi P) (C.standardLevi_le_normalizer P)

theorem leviHalfModulus_eq_one_of_mem_level (P : StandardLeviShape C.unitary)
    (x : C.standardLevi P) (hx : x ∈ (C.standardLeviPrincipalSeriesBorel P).level.subgroup) :
    C.leviHalfModulus P x = 1 := by
  have : CompactSpace (C.standardLeviPrincipalSeriesBorel P).level.subgroup :=
    isCompact_iff_compactSpace.mp (C.standardLeviPrincipalSeriesBorel P).level.isCompact
  exact Aubert.General.closedHalfCharacter_eq_one_of_compact _ _ _ _
    (C.standardLeviPrincipalSeriesBorel P).level.subgroup.subtype continuous_subtype_val ⟨x, hx⟩

theorem leviHalfModulus_eq_one_of_mem_unipotent (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary) (x : C.standardLevi P)
    (hx : x ∈ (C.standardLeviPrincipalSeriesBorel P).borel.U) :
    C.leviHalfModulus P x = 1 := by
  obtain ⟨K, hK, hxK⟩ := C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P
    {⟨x, hx⟩} isCompact_singleton
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact Aubert.General.closedHalfCharacter_eq_one_of_compact _ _ _ _
    (((C.standardLeviPrincipalSeriesBorel P).borel.U.subtype).comp K.subtype)
    (continuous_subtype_val.comp continuous_subtype_val) ⟨⟨x, hx⟩, hxK rfl⟩

/-- If the absolute value of an unramified character of the torus of a standard Levi subgroup is
`exp (a ∑ c_y ord_y)` times the absolute value of a character `ρ` of the Levi subgroup trivial on
its unipotent radical and level, for coefficients `c` constant on the blocks, irreducibility of
the unitary principal series of the Levi subgroup gives irreducibility of the principal series
of the character. -/
theorem standardLevi_principalSeries_isIrreducible [Fintype C.unitary.W]
    (P' : StandardLeviShape C.unitary)
    (hunit : (C.standardLeviPrincipalSeriesBorel P').UnitaryPrincipalSeriesIrreducible)
    (χ' : (C.standardLeviPrincipalSeriesBorel P').UnramifiedCharacter)
    (ρ : C.standardLevi P' →* ℂˣ)
    (hρU : ∀ x ∈ (C.standardLeviPrincipalSeriesBorel P').borel.U, ρ x = 1)
    (hρK : ∀ x ∈ (C.standardLeviPrincipalSeriesBorel P').level.subgroup, ρ x = 1)
    (a : ℝ) (c : C.unitary.W × Fin n → ℝ)
    (hc : ∀ w (x y : Fin n), (P'.blocks w).coordinateBlock x = (P'.blocks w).coordinateBlock y →
      c (w, x) = c (w, y))
    (habs : ∀ t : (C.standardLeviPrincipalSeriesBorel P').borel.M,
      ‖(χ'.toMonoidHom t : ℂ)‖ = Real.exp (a * ∑ y : C.unitary.W × Fin n,
        c y * (C.diagonalOrd ⟨((t : C.standardLevi P') : C.G), t.2⟩ y.1 y.2 : ℝ)) *
          ‖(ρ t : ℂ)‖) :
    ((C.standardLeviPrincipalSeriesBorel P').principalSeries χ').IsIrreducible := by
  refine (C.standardLeviPrincipalSeriesBorel P').principalSeries_isIrreducible_of_unitary hunit
    (C.levelCharacter P' a c * ρ) (fun x hx => ?_) (fun x hx => ?_) χ' (fun t => ?_)
  · rw [MonoidHom.mul_apply, hρU x hx, mul_one]
    refine C.levelCharacter_eq_one P' a c x fun w β => ?_
    rw [blockOrd, C.blockDet_eq_one_of_mem_N P' w β x hx, Units.val_one, LocalFieldData.ord_one]
  · rw [MonoidHom.mul_apply, hρK x hx, mul_one]
    exact C.levelCharacter_eq_one P' a c x fun w β => C.blockOrd_eq_zero_of_mem_K P' w β x hx
  · rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, norm_levelCharacter,
      C.levelExponent_of_mem_T P' c hc _ t.2, habs t]

/-- The absolute value of the restricted character is the product of the absolute values of the
character and of the ratio of the half moduli. -/
private theorem norm_character_apply.{v} {L G : Type v} [Group L] [TopologicalSpace L] [Group G]
    [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L]
    [NonarchimedeanGroup L] {BL : PrincipalSeries.BorelData L} {B : PrincipalSeries.BorelData G}
    (e : BL.BorelEmbedding B) (χ : B.UnramifiedCharacter) (t : BL.borel.M) :
    ‖((e.character χ).toMonoidHom t : ℂ)‖ =
      ‖(χ.toMonoidHom (e.torusEquiv t) : ℂ)‖ * ‖(e.halfModulusRatio t : ℂ)‖ := by
  rw [← norm_mul, ← Units.val_mul]
  rfl

/-- For an antidominant unramified character `χ` of the torus of the similitude group, the
principal series of the standard Levi subgroup of the level shape of `χ`, induced from the
restriction of `χ` twisted by the ratio of the half moduli, is irreducible when the unitary
principal series of that Levi subgroup are irreducible. -/
theorem levelShape_principalSeries_isIrreducible [Fintype C.unitary.W] (h2 : IsUnit (2 : S))
    (Tc : PrincipalSeries.TorusCoordinates C.principalSeriesBorel)
    (R : PrincipalSeries.RootData Tc)
    (hR : C.HasMatrixRootData Tc R (C.fullMatrixChart h2).incl none)
    (χ : C.principalSeriesBorel.UnramifiedCharacter) (hχ : R.IsAntidominant χ)
    {P' : StandardLeviShape C.unitary}
    (hP' : P' = StandardLeviShape.levelShape none ((C.fullMatrixChart h2).lambda Tc χ)
      ((C.fullMatrixChart h2).isLevelParameter_lambda Tc R hR χ hχ))
    (hunit : (C.standardLeviPrincipalSeriesBorel P').UnitaryPrincipalSeriesIrreducible) :
    ((C.standardLeviPrincipalSeriesBorel P').principalSeries
      ((C.principalSeriesBorel.restrictEmbedding (C.standardLevi P') (C.isClosed_standardLevi P')
        (C.torus_le_standardLevi P')).character χ)).IsIrreducible := by
  obtain ⟨c, hc, hnorm⟩ := (C.fullMatrixChart h2).exists_norm_eq_exp Tc χ
  have hunimod : Aubert.General.IsUnimodularModulus C.principalSeriesBorel.borel.U
      C.principalSeriesBorel.borel.closed_U :=
    Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
      (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
  refine C.standardLevi_principalSeries_isIrreducible P' hunit _ (C.leviHalfModulus P')
    (C.leviHalfModulus_eq_one_of_mem_unipotent h2 P') (C.leviHalfModulus_eq_one_of_mem_level P')
    (Real.log (Tc.q : ℝ)) c (fun w x y hxy => hc w x y ?_) (fun t => ?_)
  · subst hP'
    exact ((StandardLeviShape.coordinateBlock_levelShape_eq_iff _ w x y).mp hxy).2
  · have hratio : (C.principalSeriesBorel.restrictEmbedding (C.standardLevi P')
        (C.isClosed_standardLevi P') (C.torus_le_standardLevi P')).halfModulusRatio t =
        C.leviHalfModulus P' t :=
      (C.radicalComplement P').halfModulusRatio_apply _ _ hunimod t
    refine (norm_character_apply _ χ t).trans ?_
    rw [hnorm]
    exact congrArg₂ (· * ·) rfl (congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) hratio)

/-- For an antidominant unramified character `χ` of the torus of a standard Levi subgroup `Q`,
the principal series of the standard Levi subgroup of the level shape of `χ` inside `Q`,
induced from the restriction of `χ` twisted by the ratio of the half moduli, is irreducible when
the unitary principal series of that Levi subgroup are irreducible. -/
theorem standardLevi_levelShape_principalSeries_isIrreducible [Fintype C.unitary.W]
    (h2 : IsUnit (2 : S)) (Q : StandardLeviShape C.unitary)
    (Tc : PrincipalSeries.TorusCoordinates (C.standardLeviPrincipalSeriesBorel Q))
    (R : PrincipalSeries.RootData Tc)
    (hR : C.HasMatrixRootData Tc R (C.leviMatrixChart h2 Q).incl (some Q))
    (χ : (C.standardLeviPrincipalSeriesBorel Q).UnramifiedCharacter)
    (hχ : R.IsAntidominant χ) {P' : StandardLeviShape C.unitary}
    (hP' : P' = StandardLeviShape.levelShape (some Q) ((C.leviMatrixChart h2 Q).lambda Tc χ)
      ((C.leviMatrixChart h2 Q).isLevelParameter_lambda Tc R hR χ hχ))
    (hle : C.standardLevi P' ≤ C.standardLevi Q)
    (hunit : (C.standardLeviPrincipalSeriesBorel P').UnitaryPrincipalSeriesIrreducible) :
    ((C.standardLeviPrincipalSeriesBorel P').principalSeries
      ((C.standardLeviEmbedding hle).character χ)).IsIrreducible := by
  obtain ⟨c, hc, hnorm⟩ := (C.leviMatrixChart h2 Q).exists_norm_eq_exp Tc χ
  have hunimod : Aubert.General.IsUnimodularModulus C.principalSeriesBorel.borel.U
      C.principalSeriesBorel.borel.closed_U :=
    Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
      (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
  refine C.standardLevi_principalSeries_isIrreducible P' hunit _
    (C.leviHalfModulus P' * ((C.leviHalfModulus Q).comp (Subgroup.inclusion hle))⁻¹)
    (fun x hx => ?_) (fun x hx => ?_)
    (Real.log (Tc.q : ℝ)) c (fun w x y hxy => hc w x y ?_) (fun t => ?_)
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      C.leviHalfModulus_eq_one_of_mem_unipotent h2 P' x hx,
      C.leviHalfModulus_eq_one_of_mem_unipotent h2 Q (Subgroup.inclusion hle x)
        ((C.standardLeviEmbedding hle).map_unipotent x hx), inv_one, mul_one]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      C.leviHalfModulus_eq_one_of_mem_level P' x hx,
      C.leviHalfModulus_eq_one_of_mem_level Q (Subgroup.inclusion hle x)
        ((C.standardLeviEmbedding hle).map_level x hx), inv_one, mul_one]
  · subst hP'
    exact ((StandardLeviShape.coordinateBlock_levelShape_eq_iff _ w x y).mp hxy).2
  · have hratio : (C.standardLeviEmbedding hle).halfModulusRatio t =
        (C.leviHalfModulus P' * ((C.leviHalfModulus Q).comp (Subgroup.inclusion hle))⁻¹) t := by
      rw [C.standardLeviEmbedding_halfModulusRatio hle t,
        (C.radicalComplement P').halfModulusRatio_apply _ _ hunimod t,
        (C.radicalComplement Q).halfModulusRatio_apply _ _ hunimod
          ((C.standardLeviEmbedding hle).torusEquiv t)]
      rfl
    rw [norm_character_apply, hnorm, hratio]
    rfl

end Irreducible

end SimilitudeModel

end Langlands.BaseChange.Unitary
