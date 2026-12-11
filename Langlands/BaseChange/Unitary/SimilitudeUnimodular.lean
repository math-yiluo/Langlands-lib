import Langlands.BaseChange.Unitary.SimilitudeSatake
import Langlands.Shimura.Unitary.AntidiagonalCartan
import Langlands.Shimura.Unitary.KottwitzSatakeCartanFixedField
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Analysis.Local.ModularCharacterRegularityProof
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Unimodularity of unramified similitude groups -/

noncomputable section

set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Topology Langlands.Shimura
open scoped NNReal

open private exists_integral_diagonalization from
  Langlands.Shimura.Unitary.KottwitzSatakeCartanFixedField

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

section Transpose

private theorem form_val_eq (w : C.unitary.W) :
    (C.unitary.form w).val =
      (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) (C.unitary.B w)) := by
  ext i j
  change ((C.unitary.J w).val i j : C.unitary.B w) = _
  rw [C.standardForm, PEquiv.toMatrix_apply]
  simp [Option.mem_def]

private theorem form_inv_val_eq (w : C.unitary.W) :
    ((C.unitary.form w)⁻¹).val =
      (Fin.revPerm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) (C.unitary.B w)) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [C.form_val_eq, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp [PEquiv.toMatrix_apply, Option.mem_def, Matrix.one_apply]

/-- In the standard antidiagonal coordinates the adjoint reverses both indices. -/
theorem involution_apply_apply (x : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    C.unitary.involution x w i j = C.unitary.c w (x (C.unitary.bar w) j.rev i.rev) := by
  rw [C.unitary.involution_apply, C.form_val_eq, C.form_inv_val_eq,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp [Fin.revPerm_symm]

/-- Componentwise transposition of the matrix product algebra. -/
def transposeR (x : C.unitary.R) : C.unitary.R := fun w => (x w)ᵀ

variable {C} in
theorem transposeR_mul (x y : C.unitary.R) :
    C.transposeR (x * y) = C.transposeR y * C.transposeR x :=
  funext fun w => Matrix.transpose_mul (x w) (y w)

theorem transposeR_one : C.transposeR 1 = 1 :=
  funext fun _ => Matrix.transpose_one

variable {C} in
theorem transposeR_transposeR (x : C.unitary.R) : C.transposeR (C.transposeR x) = x :=
  funext fun w => Matrix.transpose_transpose (x w)

variable {C} in
/-- Transposition commutes with the adjoint of the antidiagonal form. -/
theorem involution_transposeR (x : C.unitary.R) :
    C.unitary.involution (C.transposeR x) = C.transposeR (C.unitary.involution x) := by
  funext w
  ext i j
  change C.unitary.involution (C.transposeR x) w i j = C.unitary.involution x w j i
  rw [C.involution_apply_apply, C.involution_apply_apply]
  rfl

theorem transposeR_scalarMatrix (s : S) : C.transposeR (C.scalarMatrix s) = C.scalarMatrix s := by
  funext w
  ext i j
  change C.scalarMatrix s w j i = C.scalarMatrix s w i j
  rw [C.scalarMatrix_apply, C.scalarMatrix_apply]
  by_cases h : i = j
  · rw [h]
  · simp [h, Ne.symm h]

theorem continuous_transposeR : Continuous C.transposeR :=
  continuous_pi fun w => (continuous_apply w).matrix_transpose

/-- Transposition of matrix units. -/
def transposeUnits (u : C.H) : C.H where
  val := C.transposeR u.val
  inv := C.transposeR u.inv
  val_inv := by rw [← transposeR_mul, u.inv_val, transposeR_one]
  inv_val := by rw [← transposeR_mul, u.val_inv, transposeR_one]

theorem continuous_transposeUnits : Continuous C.transposeUnits :=
  Units.continuous_iff.mpr ⟨C.continuous_transposeR.comp Units.continuous_val,
    C.continuous_transposeR.comp Units.continuous_coe_inv⟩

variable {C} in
private theorem involution_mul_self {u : C.H} {s : S}
    (hu : (u : C.unitary.R) * C.unitary.involution u = C.scalarMatrix s) :
    C.unitary.involution u * (u : C.unitary.R) = C.scalarMatrix s := by
  have hc : C.scalarMatrix s * (u : C.unitary.R) = u * C.scalarMatrix s :=
    Algebra.commutes (R := S) s (u : C.unitary.R)
  calc C.unitary.involution u * (u : C.unitary.R)
      = ((↑u⁻¹ : C.unitary.R) * (u * C.unitary.involution u)) * u := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : C.unitary.R) * (u * C.scalarMatrix s) := by rw [hu, mul_assoc, hc]
    _ = C.scalarMatrix s := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem transpose_mem (g : C.G) :
    (C.transposeUnits g.val.1, g.val.2) ∈ C.adjoint.similitudes := by
  rw [AlgebraInvolution.mem_similitudes_iff]
  have hg : (g.val.1 : C.unitary.R) * C.unitary.involution g.val.1 = C.scalarMatrix g.val.2 :=
    (C.adjoint.mem_similitudes_iff g.val).mp g.property
  change C.transposeR (g.val.1 : C.unitary.R) *
      C.unitary.involution (C.transposeR g.val.1) = C.scalarMatrix g.val.2
  rw [involution_transposeR, ← transposeR_mul, involution_mul_self hg, transposeR_scalarMatrix]

/-- Transposition on the similitude group: an involutive anti-automorphism. -/
def transposeG (g : C.G) : C.G := ⟨(C.transposeUnits g.val.1, g.val.2), C.transpose_mem g⟩

variable {C} in
theorem transposeG_mul (g h : C.G) :
    C.transposeG (g * h) = C.transposeG h * C.transposeG g :=
  Subtype.ext (Prod.ext (Units.ext (transposeR_mul _ _)) (mul_comm _ _))

variable {C} in
theorem transposeG_transposeG (g : C.G) : C.transposeG (C.transposeG g) = g :=
  Subtype.ext (Prod.ext (Units.ext (transposeR_transposeR _)) rfl)

theorem continuous_transposeG : Continuous C.transposeG := by
  apply Continuous.subtype_mk
  exact (C.continuous_transposeUnits.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)

/-- Transposition as a homeomorphism of the similitude group. -/
def transposeHomeomorph : C.G ≃ₜ C.G where
  toFun := C.transposeG
  invFun := C.transposeG
  left_inv := transposeG_transposeG
  right_inv := transposeG_transposeG
  continuous_toFun := C.continuous_transposeG
  continuous_invFun := C.continuous_transposeG

variable {C} in
theorem transposeG_eq_of_isDiag (g : C.G) (h : ∀ w, ((g.val.1 : C.unitary.R) w).IsDiag) :
    C.transposeG g = g :=
  Subtype.ext (Prod.ext (Units.ext (funext fun w => (h w).isSymm)) rfl)

end Transpose

section FixedIndex

variable {C}

private theorem section_fixed (x : ∀ u, C.unitary.B u) {w : C.unitary.W}
    (h : C.unitary.bar w = w) :
    C.unitary.c w (x (C.unitary.bar w)) = C.unitary.fixedConj w h (x w) := by
  have key : ∀ {u : C.unitary.W} (hu : u = w) (e : C.unitary.B u ≃+* C.unitary.B w),
      e (x u) = ((RingEquiv.cast hu.symm).trans e) (x w) := by
    intro u hu e
    subst hu
    rfl
  exact key h (C.unitary.c w)

private theorem fixedConj_fixedConj {w : C.unitary.W} (h : C.unitary.bar w = w)
    (y : C.unitary.B w) : C.unitary.fixedConj w h (C.unitary.fixedConj w h y) = y := by
  classical
  let x : ∀ u, C.unitary.B u := Pi.single w y
  have hx : x w = y := Pi.single_eq_same w y
  have h1 := C.unitary.c_involutive x w
  have h2 : C.unitary.c w (C.unitary.c (C.unitary.bar w)
      (x (C.unitary.bar (C.unitary.bar w)))) =
        C.unitary.fixedConj w h (C.unitary.c w (x (C.unitary.bar w))) :=
    section_fixed (fun u => C.unitary.c u (x (C.unitary.bar u))) h
  rw [h2, section_fixed x h, hx] at h1
  exact h1

private theorem continuous_fixedConj {w : C.unitary.W} (h : C.unitary.bar w = w) :
    Continuous (C.unitary.fixedConj w h) := by
  have key {v : C.unitary.W} (hv : v = w) (c : C.unitary.B v ≃+* C.unitary.B w)
      (hc : Continuous c) : Continuous ((RingEquiv.cast hv.symm).trans c) := by
    subst v
    exact hc
  exact key h (C.unitary.c w) (C.unitary.continuous_c w)

private theorem continuous_fixedConj_symm {w : C.unitary.W} (h : C.unitary.bar w = w) :
    Continuous (C.unitary.fixedConj w h).symm := by
  have key {v : C.unitary.W} (hv : v = w) (c : C.unitary.B v ≃+* C.unitary.B w)
      (hc : Continuous c.symm) : Continuous ((RingEquiv.cast hv.symm).trans c).symm := by
    subst v
    exact hc
  exact key h (C.unitary.c w) (C.unitary.continuous_c_symm w)

private theorem valuation_fixedConj_le_one {w : C.unitary.W} (h : C.unitary.bar w = w)
    (y : C.unitary.B w) (hy : ValuativeRel.valuation (C.unitary.B w) y ≤ 1) :
    ValuativeRel.valuation (C.unitary.B w) (C.unitary.fixedConj w h y) ≤ 1 :=
  (LocalField.valuation_le_one_map_iff (C.unitary.fixedConj w h) (continuous_fixedConj h)
    (continuous_fixedConj_symm h) y).mpr hy

/-- At an index fixed by the involution of the index set, the adjoint is the antidiagonal
adjoint for the conjugation of that factor. -/
theorem involution_apply_fixed (x : C.unitary.R) {w : C.unitary.W} (h : C.unitary.bar w = w) :
    C.unitary.involution x w =
      AntidiagonalCartan.adjoint Fin.revPerm (C.unitary.fixedConj w h).toRingHom (x w) := by
  ext i j
  rw [C.involution_apply_apply, AntidiagonalCartan.adjoint_apply]
  exact section_fixed (fun u => x u j.rev i.rev) h

private theorem involution_congr {x y : C.unitary.R} {w : C.unitary.W}
    (h : x (C.unitary.bar w) = y (C.unitary.bar w)) :
    C.unitary.involution x w = C.unitary.involution y w := by
  ext i j
  rw [C.involution_apply_apply, C.involution_apply_apply, h]

end FixedIndex

section Cartan

private theorem rev_fixed (i j : Fin n) (hi : Fin.revPerm i = i) (hj : Fin.revPerm j = j) :
    i = j := by
  rw [Fin.revPerm_apply] at hi hj
  have hi' := congrArg Fin.val hi
  have hj' := congrArg Fin.val hj
  rw [Fin.val_rev] at hi' hj'
  have := i.isLt
  have := j.isLt
  exact Fin.ext (by omega)

private theorem isDiag_of_mul_eq_smul {K : Type*} [Field K] {M N : Matrix (Fin n) (Fin n) K}
    {μ : K} (hμ : μ ≠ 0) (hN : N.IsDiag) (h : M * N = μ • 1) : M.IsDiag := by
  have hdet : N.det ≠ 0 := by
    intro h0
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at h'
    exact pow_ne_zero _ hμ h'.symm
  intro i j hij
  have hNj : N j j ≠ 0 := by
    rw [← hN.diagonal_diag, Matrix.det_diagonal] at hdet
    exact Finset.prod_ne_zero_iff.mp hdet j (Finset.mem_univ j)
  have hij' := congrFun (congrFun h i) j
  rw [← hN.diagonal_diag, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.one_apply_ne hij,
    smul_zero] at hij'
  exact (mul_eq_zero.mp hij').resolve_right hNj

private theorem entries_of_mem_integralRange {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {m : ℕ} {k : GL (Fin m) K}
    (hk : k ∈ GeneralLinear.Iwasawa.integralRange v m) :
    (∀ i j, v (k.val i j) ≤ 1) ∧ ∀ i j, v ((k⁻¹).val i j) ≤ 1 := by
  obtain ⟨k', rfl⟩ := hk
  refine ⟨fun i j => (k'.val i j).2, fun i j => ?_⟩
  rw [← map_inv]
  exact ((k'⁻¹).val i j).2

theorem scalar_ne_zero (t : Sˣ) (w : C.unitary.W) : C.scalar (t : S) w ≠ 0 := by
  have h := congrFun (show C.scalar (t : S) * C.scalar ((t⁻¹ : Sˣ) : S) = 1 by
    rw [← map_mul, Units.mul_inv, map_one]) w
  exact left_ne_zero_of_mul_eq_one h

variable {C} in
theorem component_mul_involution {x : C.unitary.R} {t : S}
    (hx : x * C.unitary.involution x = C.scalarMatrix t) (w : C.unitary.W) :
    x w * C.unitary.involution x w =
      C.scalar t w • (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) := by
  have h : x w * C.unitary.involution x w = C.scalarMatrix t w := congrFun hx w
  rw [h]
  ext i j
  rw [C.scalarMatrix_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

variable [LinearOrder C.unitary.W]

/-- An element assembled from given matrices at the fixed indices and at the smaller index of
each exchanged pair, completed by the inverse adjoint at the larger index. -/
def mixMatrix (L : ∀ w, GL (Fin n) (C.unitary.B w))
    (A : ∀ w, C.unitary.bar w = w → Matrix (Fin n) (Fin n) (C.unitary.B w)) : C.unitary.R :=
  fun w => if h : C.unitary.bar w = w then A w h
    else if w < C.unitary.bar w then (L w).val
    else C.unitary.involution (fun u => ((L u)⁻¹).val) w

variable (L : ∀ w, GL (Fin n) (C.unitary.B w))
  (A : ∀ w, C.unitary.bar w = w → Matrix (Fin n) (Fin n) (C.unitary.B w))

theorem mixMatrix_fixed {w : C.unitary.W} (h : C.unitary.bar w = w) :
    C.mixMatrix L A w = A w h := by
  simp only [mixMatrix]
  rw [dite_eq_left h]

theorem mixMatrix_lt {w : C.unitary.W} (h : C.unitary.bar w ≠ w) (hw : w < C.unitary.bar w) :
    C.mixMatrix L A w = (L w).val := by
  simp only [mixMatrix]
  rw [dite_eq_right h, ite_eq_left hw]

theorem mixMatrix_gt {w : C.unitary.W} (h : C.unitary.bar w ≠ w) (hw : ¬ w < C.unitary.bar w) :
    C.mixMatrix L A w = C.unitary.involution (fun u => ((L u)⁻¹).val) w := by
  simp only [mixMatrix]
  rw [dite_eq_right h, ite_eq_right hw]

theorem mixMatrix_mul_involution
    (hA : ∀ w h, A w h * AntidiagonalCartan.adjoint Fin.revPerm
      (C.unitary.fixedConj w h).toRingHom (A w h) = 1) :
    C.mixMatrix L A * C.unitary.involution (C.mixMatrix L A) = 1 := by
  let Li : C.unitary.R := fun u => ((L u)⁻¹).val
  let Lv : C.unitary.R := fun u => (L u).val
  have hLLi : Lv * Li = 1 := funext fun u => by
    change (L u).val * ((L u)⁻¹).val = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  funext w
  change C.mixMatrix L A w * C.unitary.involution (C.mixMatrix L A) w = 1
  by_cases h : C.unitary.bar w = w
  · rw [involution_apply_fixed (C.mixMatrix L A) h, C.mixMatrix_fixed L A h]
    exact hA w h
  have hb : C.unitary.bar (C.unitary.bar w) = w := C.unitary.bar_involutive w
  have hb' : C.unitary.bar (C.unitary.bar w) ≠ C.unitary.bar w := by
    rw [hb]
    exact Ne.symm h
  by_cases hw : w < C.unitary.bar w
  · have hkb : C.mixMatrix L A (C.unitary.bar w) =
        C.unitary.involution Li (C.unitary.bar w) := by
      refine C.mixMatrix_gt L A hb' ?_
      rw [hb]
      exact not_lt.mpr hw.le
    rw [C.mixMatrix_lt L A h hw, involution_congr (y := C.unitary.involution Li) hkb,
      C.unitary.involution.involutive]
    exact congrFun hLLi w
  · have hkb : C.mixMatrix L A (C.unitary.bar w) = Lv (C.unitary.bar w) := by
      refine C.mixMatrix_lt L A hb' ?_
      rw [hb]
      exact lt_of_le_of_ne (not_lt.mp hw) h
    rw [C.mixMatrix_gt L A h hw, involution_congr (y := Lv) hkb]
    change (C.unitary.involution Li * C.unitary.involution Lv) w = 1
    rw [← C.unitary.involution.apply_mul, hLLi, C.unitary.involution.apply_one]
    rfl

theorem mixMatrix_mem_order
    (hL : ∀ w, L w ∈ GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation (C.unitary.B w)) n)
    (hA : ∀ w h i j, ValuativeRel.valuation (C.unitary.B w) (A w h i j) ≤ 1) :
    C.mixMatrix L A ∈ C.unitary.order := by
  have hLi : (fun u => ((L u)⁻¹).val : C.unitary.R) ∈ C.unitary.order :=
    fun u i j => (entries_of_mem_integralRange _ (hL u)).2 i j
  have hI := C.unitary.involution_mem_order hLi
  intro w i j
  by_cases h : C.unitary.bar w = w
  · rw [C.mixMatrix_fixed L A h]
    exact hA w h i j
  · by_cases hw : w < C.unitary.bar w
    · rw [C.mixMatrix_lt L A h hw]
      exact (entries_of_mem_integralRange _ (hL w)).1 i j
    · rw [C.mixMatrix_gt L A h hw]
      exact hI w i j

end Cartan

section Modular

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- An integral unitary matrix gives an element of the hyperspecial subgroup. -/
theorem exists_mem_K_of_unitary (k : C.unitary.R) (hk : k * C.unitary.involution k = 1)
    (hko : k ∈ C.unitary.order) :
    ∃ u : C.G, u ∈ C.K.subgroup ∧ (u.val.1 : C.unitary.R) = k := by
  have hk' : C.unitary.involution k * k = 1 :=
    funext fun w => mul_eq_one_comm.mp (congrFun hk w)
  let u0 : C.H := ⟨k, C.unitary.involution k, hk, hk'⟩
  have hmem : (u0, (1 : Sˣ)) ∈ C.adjoint.similitudes := by
    rw [AlgebraInvolution.mem_similitudes_iff]
    change k * C.unitary.involution k = algebraMap S C.unitary.R 1
    rw [map_one]
    exact hk
  refine ⟨⟨(u0, 1), hmem⟩, ?_, rfl⟩
  change (u0 : C.unitary.R) ∈ C.unitary.order ∧ ((u0⁻¹ : C.H) : C.unitary.R) ∈ C.unitary.order
  exact ⟨hko, C.unitary.involution_mem_order hko⟩

/-- Cartan decomposition with a transposition-invariant middle factor: every similitude can be
moved by the hyperspecial subgroup on both sides to a matrix that is diagonal at every factor. -/
theorem exists_mem_K_transposeG_fixed (g : C.G) :
    ∃ u₁ ∈ C.K.subgroup, ∃ u₂ ∈ C.K.subgroup,
      C.transposeG (u₁ * g * u₂) = u₁ * g * u₂ := by
  classical
  let : LinearOrder C.unitary.W := LinearOrder.lift' (Finite.equivFin C.unitary.W)
    (Finite.equivFin C.unitary.W).injective
  let X : C.unitary.R := (g.val.1 : C.unitary.R)
  have hX : X * C.unitary.involution X = C.scalarMatrix g.val.2 :=
    (C.adjoint.mem_similitudes_iff g.val).mp g.property
  have hdiag (w : C.unitary.W) := exists_integral_diagonalization
    (ValuativeRel.valuation (C.unitary.B w)) n (MulEquiv.piUnits g.val.1 w)
  choose l hl r hr hlr using hdiag
  have hfix (w : C.unitary.W) (h : C.unitary.bar w = w) :=
    AntidiagonalCartan.antidiagonalCartan (v := ValuativeRel.valuation (C.unitary.B w))
      (r := Fin.revPerm) (c := (C.unitary.fixedConj w h).toRingHom)
      (fun i => by simp) rev_fixed (fixedConj_fixedConj h) (valuation_fixedConj_le_one h)
      (X w) (C.scalar (g.val.2 : S) w) (C.scalar_ne_zero g.val.2 w)
      (by rw [← involution_apply_fixed X h]; exact component_mul_involution hX w)
  choose A B hA hB hAB using hfix
  obtain ⟨u₁, hu₁, hu₁v⟩ := C.exists_mem_K_of_unitary (C.mixMatrix l A)
    (C.mixMatrix_mul_involution l A fun w h => (hA w h).2)
    (C.mixMatrix_mem_order l A hl fun w h => (hA w h).1)
  obtain ⟨u₂, hu₂, hu₂v⟩ := C.exists_mem_K_of_unitary (C.mixMatrix r B)
    (C.mixMatrix_mul_involution r B fun w h => (hB w h).2)
    (C.mixMatrix_mem_order r B hr fun w h => (hB w h).1)
  refine ⟨u₁, hu₁, u₂, hu₂, transposeG_eq_of_isDiag _ ?_⟩
  have hY : ((u₁ * g * u₂).val.1 : C.unitary.R) = C.mixMatrix l A * X * C.mixMatrix r B := by
    rw [← hu₁v, ← hu₂v]
    rfl
  have hYY : ((u₁ * g * u₂).val.1 : C.unitary.R) *
      C.unitary.involution ((u₁ * g * u₂).val.1 : C.unitary.R) =
        C.scalarMatrix (u₁ * g * u₂).val.2 :=
    (C.adjoint.mem_similitudes_iff (u₁ * g * u₂).val).mp (u₁ * g * u₂).property
  have hprim (w : C.unitary.W) (h : C.unitary.bar w ≠ w) (hw : w < C.unitary.bar w) :
      (((u₁ * g * u₂).val.1 : C.unitary.R) w).IsDiag := by
    rw [hY]
    change (C.mixMatrix l A w * X w * C.mixMatrix r B w).IsDiag
    rw [C.mixMatrix_lt l A h hw, C.mixMatrix_lt r B h hw]
    exact hlr w
  intro w
  by_cases h : C.unitary.bar w = w
  · rw [hY]
    change (C.mixMatrix l A w * X w * C.mixMatrix r B w).IsDiag
    rw [C.mixMatrix_fixed l A h, C.mixMatrix_fixed r B h]
    exact hAB w h
  by_cases hw : w < C.unitary.bar w
  · exact hprim w h hw
  have hb := C.unitary.bar_involutive w
  have hYb := hprim (C.unitary.bar w) (by rw [hb]; exact Ne.symm h)
    (by rw [hb]; exact lt_of_le_of_ne (not_lt.mp hw) h)
  have hInvDiag : (C.unitary.involution ((u₁ * g * u₂).val.1 : C.unitary.R) w).IsDiag := by
    intro i j hij
    rw [C.involution_apply_apply, hYb (fun e => hij (Fin.rev_injective e).symm), map_zero]
  exact isDiag_of_mul_eq_smul (C.scalar_ne_zero _ w) hInvDiag (component_mul_involution hYY w)

/-- The similitude group is second countable. -/
theorem secondCountableTopology_similitudes : SecondCountableTopology C.G := by
  let (w : C.unitary.W) : SecondCountableTopology (C.unitary.B w) :=
    Langlands.LocalFieldTopology.secondCountableTopology _
  let (w : C.unitary.W) : SecondCountableTopology (Matrix (Fin n) (Fin n) (C.unitary.B w)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → C.unitary.B w))
  let : SecondCountableTopology C.unitary.R :=
    inferInstanceAs (SecondCountableTopology (∀ w : C.unitary.W,
      Matrix (Fin n) (Fin n) (C.unitary.B w)))
  let : SecondCountableTopology C.unitary.Rᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology C.H := Units.isInducing_embedProduct.secondCountableTopology
  exact C.isClosedEmbedding_matrixUnit.isInducing.secondCountableTopology

/-- The similitude group is unimodular. -/
theorem modularCharacter_eq_one (g : C.G) : modularCharacter g = 1 := by
  let := C.secondCountableTopology_similitudes
  obtain ⟨u₁, hu₁, u₂, hu₂, hfix⟩ := C.exists_mem_K_transposeG_fixed g
  have h := ModularCharacter.modularCharacter_eq_one_of_anti C.transposeHomeomorph
    transposeG_mul hfix
  rw [map_mul, map_mul, Haar.modularCharacter_eq_one_of_mem_compactOpen C.K.openSubgroup
    C.K.isCompact hu₁, Haar.modularCharacter_eq_one_of_mem_compactOpen C.K.openSubgroup
    C.K.isCompact hu₂, one_mul, mul_one] at h
  exact h

/-- Every Haar measure on the similitude group is right invariant. -/
theorem isMulRightInvariant_of_isHaarMeasure [MeasurableSpace C.G] [BorelSpace C.G]
    (μ : Measure C.G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  let := C.secondCountableTopology_similitudes
  exact ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    C.modularCharacter_eq_one μ

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

/-- The normalized Haar measure on the similitude group is right invariant. -/
theorem normalizedHaar_isMulRightInvariant : C.normalizedHaar.IsMulRightInvariant := by
  have : C.normalizedHaar.IsHaarMeasure := by
    unfold normalizedHaar
    infer_instance
  exact C.isMulRightInvariant_of_isHaarMeasure _

end Modular

end SimilitudeModel

end Langlands.BaseChange.Unitary
