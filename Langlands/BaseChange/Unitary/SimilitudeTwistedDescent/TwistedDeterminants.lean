import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.BaseChangeBasis
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingUpperProjection

/-! # Twisted determinants on the strictly upper blocks

Let `D` be an unramified similitude datum over `F` with cyclic étale algebra `L`, generator `θ`
on the upper matrix algebra `R_L`, `P` a standard Levi shape of the base model and `PL` its
scalar extension. Let `y` be a block-diagonal unit of `R_L` whose ordered norm
`y θ(y) ⋯ θ^(d-1)(y)` is conjugate, by a block-diagonal unit, to the base change of a unit `γ`
of `R_F`. This module compares two determinants over `F` on the strictly upper blocks:

- `det_id_sub_twistedUpper_eq`: the determinant of `1 - Ad(y⁻¹) ∘ θ⁻¹` on the strictly upper
  blocks of `R_L` equals the determinant of `1 - Ad(γ⁻¹)` on those of `R_F`;
- `det_ringUpperConjExtend_pow_eq`: the `d`-th powers of the determinants of `Ad(y)` and
  `Ad(γ)` on the strictly upper blocks agree.

Both determinants are taken on the whole matrix algebra, of operators that act through the
projection onto the strictly upper blocks. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

/-! ### Ordered norms of inverses -/

section OrderedNorm

variable {A : Type*} [Group A]

theorem orderedNorm_succ_left (σ : MulAut A) (m : ℕ) (x : A) :
    orderedNorm σ (m + 1) x = x * σ (orderedNorm σ m x) := by
  simp only [orderedNorm, List.range_succ_eq_map, List.map_cons, List.prod_cons, pow_zero,
    MulAut.one_apply, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ', MulAut.mul_apply]

theorem orderedNorm_inv_inv (σ : MulAut A) (m : ℕ) (x : A) :
    orderedNorm σ⁻¹ (m + 1) x⁻¹ = ((σ⁻¹ ^ m) (orderedNorm σ (m + 1) x))⁻¹ := by
  induction m with
  | zero =>
    simp [orderedNorm]
    rfl
  | succ m ih =>
    rw [orderedNorm_succ σ⁻¹ (m + 1), ih, orderedNorm_succ_left σ (m + 1), map_mul, map_inv,
      mul_inv_rev, pow_succ σ⁻¹ m, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]

/-- If `σ ^ d = 1` with `0 < d`, the ordered `σ⁻¹`-norm of `x⁻¹` is the conjugate by `x` of the
inverse of the ordered `σ`-norm of `x`. -/
theorem orderedNorm_inv_inv_of_pow_eq_one (σ : MulAut A) {d : ℕ} (hd : 0 < d) (hσ : σ ^ d = 1)
    (x : A) : orderedNorm σ⁻¹ d x⁻¹ = x⁻¹ * (orderedNorm σ d x)⁻¹ * x := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : σ⁻¹ ^ m = σ := by
    rw [inv_pow, inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hσ)
  rw [orderedNorm_inv_inv, hm, apply_orderedNorm, hσ, MulAut.one_apply]
  group

end OrderedNorm

/-! ### Block-diagonal units and conjugation on the strictly upper blocks -/

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel.{u, v} S n)
  (P : StandardLeviShape C.unitary)

theorem one_mem_ringDiagBlocks : (1 : C.unitary.R) ∈ C.ringDiagBlocks P := by
  intro w i j h
  change (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) i j = 0
  exact Matrix.one_apply_ne fun hij => h (hij ▸ rfl)

theorem mul_mem_ringDiagBlocks {X Y : C.unitary.R} (hX : X ∈ C.ringDiagBlocks P)
    (hY : Y ∈ C.ringDiagBlocks P) : X * Y ∈ C.ringDiagBlocks P := by
  have h := C.mul_mem_ringBlockSupport P hX hY (C.one_mem_ringDiagBlocks P)
  rwa [mul_one] at h

/-- The units that are block diagonal together with their inverses. -/
def ringDiagUnits : Subgroup C.H where
  carrier := {g | g.val ∈ C.ringDiagBlocks P ∧ (g⁻¹).val ∈ C.ringDiagBlocks P}
  mul_mem' {g h} hg hh := ⟨by rw [Units.val_mul]; exact C.mul_mem_ringDiagBlocks P hg.1 hh.1,
    by rw [mul_inv_rev, Units.val_mul]; exact C.mul_mem_ringDiagBlocks P hh.2 hg.2⟩
  one_mem' := ⟨C.one_mem_ringDiagBlocks P, by
    rw [inv_one]
    exact C.one_mem_ringDiagBlocks P⟩
  inv_mem' {g} hg := ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

theorem mem_ringDiagUnits {g : C.H} :
    g ∈ C.ringDiagUnits P ↔ g.val ∈ C.ringDiagBlocks P ∧ (g⁻¹).val ∈ C.ringDiagBlocks P :=
  Iff.rfl

theorem matrixUnit_mem_ringDiagUnits {x : C.G} (hx : x ∈ C.standardLevi P) :
    C.matrixUnit x ∈ C.ringDiagUnits P :=
  (C.mem_ringDiagUnits P).mpr
    ⟨C.matrixUnit_mem_ringDiagBlocks P hx, C.matrixUnit_inv_mem_ringDiagBlocks P hx⟩

theorem ringConjLinear_ringUpperProj_of_mem {g : C.H} (hg : g ∈ C.ringDiagUnits P)
    (X : C.unitary.R) :
    C.ringConjLinear g (C.ringUpperProj P X) = C.ringUpperProj P (C.ringConjLinear g X) :=
  C.ringConjLinear_ringUpperProj P ((C.mem_ringDiagUnits P).mp hg).1
    ((C.mem_ringDiagUnits P).mp hg).2 X

theorem ringUpperProj_ringUpperProj (X : C.unitary.R) :
    C.ringUpperProj P (C.ringUpperProj P X) = C.ringUpperProj P X :=
  C.ringSupportProj_of_mem (C.ringSupportProj_mem _ X)

/-- Conjugation by a unit as a linear equivalence. -/
def ringConjEquiv (g : C.H) : C.unitary.R ≃ₗ[S] C.unitary.R :=
  LinearEquiv.ofLinearMap (C.ringConjLinear g) (C.ringConjLinear g⁻¹)
    (by rw [← ringConjLinear_mul, mul_inv_cancel, ringConjLinear_one])
    (by rw [← ringConjLinear_mul, inv_mul_cancel, ringConjLinear_one])

theorem ringConjEquiv_apply (g : C.H) (X : C.unitary.R) :
    C.ringConjEquiv g X = C.ringConjLinear g X := rfl

theorem ringConjEquiv_symm_apply (g : C.H) (X : C.unitary.R) :
    (C.ringConjEquiv g).symm X = C.ringConjLinear g⁻¹ X := rfl

/-- Conjugation by `g` after the projection onto the strictly upper blocks. -/
def ringUpperConj (g : C.H) : C.unitary.R →ₗ[S] C.unitary.R :=
  C.ringConjLinear g ∘ₗ C.ringUpperProj P

theorem ringUpperConj_apply (g : C.H) (X : C.unitary.R) :
    C.ringUpperConj P g X = C.ringConjLinear g (C.ringUpperProj P X) := rfl

theorem ringUpperConj_mul (g : C.H) {h : C.H} (hh : h ∈ C.ringDiagUnits P) :
    C.ringUpperConj P (g * h) = C.ringUpperConj P g ∘ₗ C.ringUpperConj P h := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, ringUpperConj_apply, ringUpperConj_apply, ringUpperConj_apply,
    ringConjLinear_mul, LinearMap.comp_apply, ← C.ringConjLinear_ringUpperProj_of_mem P hh,
    ringUpperProj_ringUpperProj]

/-- Conjugating the argument of `ringUpperConj` by a block-diagonal unit conjugates the
operator. -/
theorem ringUpperConj_conj {c : C.H} (hc : c ∈ C.ringDiagUnits P) (x : C.H) :
    C.ringUpperConj P (c⁻¹ * x * c) =
      (C.ringConjEquiv c).symm.toLinearMap ∘ₗ C.ringUpperConj P x ∘ₗ
        (C.ringConjEquiv c).toLinearMap := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    ringConjEquiv_apply, ringConjEquiv_symm_apply, ringUpperConj_apply, ringUpperConj_apply,
    ringConjLinear_mul, ringConjLinear_mul, LinearMap.comp_apply, LinearMap.comp_apply,
    C.ringConjLinear_ringUpperProj_of_mem P hc]

/-- Conjugation by `g` on the strictly upper blocks, extended by the identity on the other
positions. -/
def ringUpperConjExtend (g : C.H) : C.unitary.R →ₗ[S] C.unitary.R :=
  C.ringUpperConj P g + (LinearMap.id - C.ringUpperProj P)

theorem ringUpperConjExtend_apply (g : C.H) (X : C.unitary.R) :
    C.ringUpperConjExtend P g X =
      C.ringConjLinear g (C.ringUpperProj P X) + (X - C.ringUpperProj P X) := rfl

theorem ringUpperConjExtend_mul (g : C.H) {h : C.H} (hh : h ∈ C.ringDiagUnits P) :
    C.ringUpperConjExtend P (g * h) =
      C.ringUpperConjExtend P g ∘ₗ C.ringUpperConjExtend P h := by
  refine LinearMap.ext fun X => ?_
  have h1 : C.ringUpperProj P (C.ringConjLinear h (C.ringUpperProj P X)) =
      C.ringConjLinear h (C.ringUpperProj P X) := by
    rw [← C.ringConjLinear_ringUpperProj_of_mem P hh, ringUpperProj_ringUpperProj]
  have h2 : C.ringUpperProj P (X - C.ringUpperProj P X) = 0 := by
    rw [map_sub, ringUpperProj_ringUpperProj, sub_self]
  rw [LinearMap.comp_apply, ringUpperConjExtend_apply, ringUpperConjExtend_apply,
    ringUpperConjExtend_apply, ringConjLinear_mul, LinearMap.comp_apply, map_add, h1, h2,
    add_zero]
  abel

theorem ringUpperConjExtend_conj {c : C.H} (hc : c ∈ C.ringDiagUnits P) (x : C.H) :
    C.ringUpperConjExtend P (c⁻¹ * x * c) =
      (C.ringConjEquiv c).symm.toLinearMap ∘ₗ C.ringUpperConjExtend P x ∘ₗ
        (C.ringConjEquiv c).toLinearMap := by
  refine LinearMap.ext fun X => ?_
  have hinv : ∀ Y, C.ringConjLinear c⁻¹ (C.ringConjLinear c Y) = Y := fun Y => by
    rw [← LinearMap.comp_apply, ← ringConjLinear_mul, inv_mul_cancel, ringConjLinear_one,
      LinearMap.id_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    ringConjEquiv_apply, ringConjEquiv_symm_apply, ringUpperConjExtend_apply,
    ringUpperConjExtend_apply, ← C.ringConjLinear_ringUpperProj_of_mem P hc, map_add, map_sub,
    hinv, hinv, ringConjLinear_mul, ringConjLinear_mul, LinearMap.comp_apply,
    LinearMap.comp_apply]

/-- The determinant of an endomorphism conjugated by `ringConjLinear c`. -/
theorem det_ringConjLinear_conj (c : C.H) (f : C.unitary.R →ₗ[S] C.unitary.R) :
    LinearMap.det ((C.ringConjEquiv c).symm.toLinearMap ∘ₗ f ∘ₗ (C.ringConjEquiv c).toLinearMap) =
      LinearMap.det f :=
  LinearMap.det_conj f (C.ringConjEquiv c).symm

end SimilitudeModel

/-! ### The generator and the base change on the strictly upper blocks -/

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

attribute [local instance] upperMatrixModule upperMatrix_isScalarTower finiteDimensional_baseMatrix
  free_upperMatrix finite_upperMatrix

/-- The coefficient action at a factor `w` depends only on the factors with the same source
as `w`. -/
theorem coefficientAction_congr (x x' : D.upper.M) (w : D.upper.unitary.W)
    (h : ∀ k, D.componentSource k = D.componentSource w → x k = x' k) :
    D.coefficientAction x w = D.coefficientAction x' w := by
  classical
  let e : D.base.M := fun j => if j = D.componentSource w then 1 else 0
  have hprod : D.coefficientExtend e * (x - x') = 0 := by
    funext k
    change D.coefficientExtend e k * (x - x') k = 0
    rw [D.coefficientExtend_apply]
    by_cases hk : D.componentSource k = D.componentSource w
    · rw [Pi.sub_apply, h k hk, sub_self, mul_zero]
    · simp [e, hk]
  have he := congrFun (congrArg D.coefficientAction hprod) w
  rw [map_mul, map_zero, D.coefficientAction_extend, map_sub] at he
  change D.coefficientExtend e w * (D.coefficientAction x w - D.coefficientAction x' w) = 0 at he
  have h0 : D.coefficientAction x w - D.coefficientAction x' w = 0 := by
    simpa [D.coefficientExtend_apply, e] using he
  exact sub_eq_zero.mp h0

/-- The generator commutes with the projection onto positions defined through the source
factor. -/
theorem matrixAction_ringSupportProj (Q : D.base.unitary.W → Fin n → Fin n → Prop)
    (X : D.upper.unitary.R) :
    D.matrixAction (D.upper.ringSupportProj (fun k => Q (D.componentSource k)) X) =
      D.upper.ringSupportProj (fun k => Q (D.componentSource k)) (D.matrixAction X) := by
  classical
  funext w i j
  rw [SimilitudeModel.ringSupportProj_apply, matrixAction_apply, matrixAction_apply]
  by_cases hQ : Q (D.componentSource w) i j
  · rw [ite_eq_left hQ]
    refine D.coefficientAction_congr _ _ w fun k hk => ?_
    rw [SimilitudeModel.ringSupportProj_apply, ite_eq_left (show Q (D.componentSource k) i j by
      rw [hk]; exact hQ)]
  · rw [ite_eq_right hQ]
    have h0 := D.coefficientAction_congr
      (fun k => D.upper.ringSupportProj (fun k => Q (D.componentSource k)) X k i j) 0 w
      fun k hk => by
        change D.upper.ringSupportProj (fun k => Q (D.componentSource k)) X k i j = 0
        rw [SimilitudeModel.ringSupportProj_apply, ite_eq_right (show ¬ Q (D.componentSource k) i j by
          rw [hk]; exact hQ)]
    rw [h0, map_zero]
    rfl

theorem matrixAction_symm_ringSupportProj (Q : D.base.unitary.W → Fin n → Fin n → Prop)
    (X : D.upper.unitary.R) :
    D.matrixAction.symm (D.upper.ringSupportProj (fun k => Q (D.componentSource k)) X) =
      D.upper.ringSupportProj (fun k => Q (D.componentSource k)) (D.matrixAction.symm X) := by
  apply D.matrixAction.injective
  rw [RingEquiv.apply_symm_apply, matrixAction_ringSupportProj, RingEquiv.apply_symm_apply]

theorem matrixAction_mem_ringSupportSubmodule (Q : D.base.unitary.W → Fin n → Fin n → Prop)
    {X : D.upper.unitary.R}
    (hX : X ∈ D.upper.ringSupportSubmodule fun k => Q (D.componentSource k)) :
    D.matrixAction X ∈ D.upper.ringSupportSubmodule fun k => Q (D.componentSource k) := by
  rw [← D.upper.ringSupportProj_of_mem hX, matrixAction_ringSupportProj]
  exact D.upper.ringSupportProj_mem _ _

theorem matrixAction_symm_mem_ringSupportSubmodule
    (Q : D.base.unitary.W → Fin n → Fin n → Prop) {X : D.upper.unitary.R}
    (hX : X ∈ D.upper.ringSupportSubmodule fun k => Q (D.componentSource k)) :
    D.matrixAction.symm X ∈ D.upper.ringSupportSubmodule fun k => Q (D.componentSource k) := by
  rw [← D.upper.ringSupportProj_of_mem hX, matrixAction_symm_ringSupportProj]
  exact D.upper.ringSupportProj_mem _ _

variable (P : StandardLeviShape D.base.unitary)

theorem matrixAction_ringUpperProj (X : D.upper.unitary.R) :
    D.matrixAction (D.upper.ringUpperProj (D.upperLeviShape P) X) =
      D.upper.ringUpperProj (D.upperLeviShape P) (D.matrixAction X) :=
  D.matrixAction_ringSupportProj (D.base.upperPositions P) X

theorem matrixAction_symm_ringUpperProj (X : D.upper.unitary.R) :
    D.matrixAction.symm (D.upper.ringUpperProj (D.upperLeviShape P) X) =
      D.upper.ringUpperProj (D.upperLeviShape P) (D.matrixAction.symm X) :=
  D.matrixAction_symm_ringSupportProj (D.base.upperPositions P) X

theorem ambientAction_val (h : D.upper.H) : (D.ambientAction h).val = D.matrixAction h.val :=
  rfl

theorem ambientAction_inv_val (h : D.upper.H) :
    ((D.ambientAction⁻¹) h).val = D.matrixAction.symm h.val := rfl

theorem ambientAction_mem_ringDiagUnits {h : D.upper.H}
    (hh : h ∈ D.upper.ringDiagUnits (D.upperLeviShape P)) :
    D.ambientAction h ∈ D.upper.ringDiagUnits (D.upperLeviShape P) := by
  rw [SimilitudeModel.mem_ringDiagUnits] at hh ⊢
  rw [← map_inv, ambientAction_val, ambientAction_val]
  exact ⟨D.matrixAction_mem_ringSupportSubmodule (fun v i j => P.blockOf v i = P.blockOf v j)
    hh.1, D.matrixAction_mem_ringSupportSubmodule (fun v i j => P.blockOf v i = P.blockOf v j)
    hh.2⟩

theorem ambientAction_inv_mem_ringDiagUnits {h : D.upper.H}
    (hh : h ∈ D.upper.ringDiagUnits (D.upperLeviShape P)) :
    (D.ambientAction⁻¹) h ∈ D.upper.ringDiagUnits (D.upperLeviShape P) := by
  rw [SimilitudeModel.mem_ringDiagUnits] at hh ⊢
  rw [← map_inv, ambientAction_inv_val, ambientAction_inv_val]
  exact ⟨D.matrixAction_symm_mem_ringSupportSubmodule
    (fun v i j => P.blockOf v i = P.blockOf v j) hh.1,
    D.matrixAction_symm_mem_ringSupportSubmodule (fun v i j => P.blockOf v i = P.blockOf v j)
    hh.2⟩

theorem ambientAction_pow_mem_ringDiagUnits (m : ℕ) {h : D.upper.H}
    (hh : h ∈ D.upper.ringDiagUnits (D.upperLeviShape P)) :
    (D.ambientAction ^ m) h ∈ D.upper.ringDiagUnits (D.upperLeviShape P) := by
  induction m with
  | zero => rwa [pow_zero, MulAut.one_apply]
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply]
    exact D.ambientAction_mem_ringDiagUnits P ih

theorem ambientAction_inv_pow_mem_ringDiagUnits (m : ℕ) {h : D.upper.H}
    (hh : h ∈ D.upper.ringDiagUnits (D.upperLeviShape P)) :
    (D.ambientAction⁻¹ ^ m) h ∈ D.upper.ringDiagUnits (D.upperLeviShape P) := by
  induction m with
  | zero => rwa [pow_zero, MulAut.one_apply]
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply]
    exact D.ambientAction_inv_mem_ringDiagUnits P ih

theorem orderedNorm_mem_ringDiagUnits (σ : MulAut D.upper.H)
    (hσ : ∀ m : ℕ, ∀ h ∈ D.upper.ringDiagUnits (D.upperLeviShape P),
      (σ ^ m) h ∈ D.upper.ringDiagUnits (D.upperLeviShape P))
    (m : ℕ) {h : D.upper.H} (hh : h ∈ D.upper.ringDiagUnits (D.upperLeviShape P)) :
    orderedNorm σ m h ∈ D.upper.ringDiagUnits (D.upperLeviShape P) := by
  induction m with
  | zero => exact Subgroup.one_mem _
  | succ m ih =>
    rw [orderedNorm_succ]
    exact Subgroup.mul_mem _ ih (hσ m h hh)

/-- The base change commutes with the projections onto the strictly upper blocks. -/
theorem matrixExtend_ringUpperProj (X : D.base.unitary.R) :
    D.matrixExtend (D.base.ringUpperProj P X) =
      D.upper.ringUpperProj (D.upperLeviShape P) (D.matrixExtend X) := by
  classical
  have hE : ∀ (Y : D.base.unitary.R) (k : D.upper.unitary.W) (i j : Fin n),
      D.matrixExtend Y k i j = D.componentExtend k (Y (D.componentSource k) i j) :=
    fun Y k i j => D.coefficientExtend_apply (fun w => Y w i j) k
  funext k i j
  rw [SimilitudeModel.ringSupportProj_apply, hE, hE, SimilitudeModel.ringSupportProj_apply]
  by_cases hQ : D.base.upperPositions P (D.componentSource k) i j
  · rw [ite_eq_left hQ,
      ite_eq_left (show D.upper.upperPositions (D.upperLeviShape P) k i j from hQ)]
  · rw [ite_eq_right hQ,
      ite_eq_right (show ¬ D.upper.upperPositions (D.upperLeviShape P) k i j from hQ), map_zero]

theorem matrixExtend_ringConjLinear (g : D.base.H) (X : D.base.unitary.R) :
    D.matrixExtend (D.base.ringConjLinear g X) =
      D.upper.ringConjLinear (D.ambientExtend g) (D.matrixExtend X) := by
  rw [SimilitudeModel.ringConjLinear_apply, SimilitudeModel.ringConjLinear_apply, ← map_inv,
    map_mul, map_mul]
  rfl

/-- The generator on matrices as an `F`-linear equivalence. -/
def matrixActionLinearEquiv : D.upper.unitary.R ≃ₗ[F] D.upper.unitary.R where
  toFun := D.matrixAction
  invFun := D.matrixAction.symm
  left_inv := D.matrixAction.left_inv
  right_inv := D.matrixAction.right_inv
  map_add' := map_add _
  map_smul' c X := by
    rw [RingHom.id_apply, upperMatrix_smul_def, upperMatrix_smul_def, matrixAction_smul,
      AlgEquiv.commutes]

theorem matrixActionLinearEquiv_apply (X : D.upper.unitary.R) :
    D.matrixActionLinearEquiv X = D.matrixAction X := rfl

theorem matrixActionLinearEquiv_symm_apply (X : D.upper.unitary.R) :
    D.matrixActionLinearEquiv.symm X = D.matrixAction.symm X := rfl

/-! ### The twisted Jacobian determinant -/

theorem ringUpperConj_ambientAction_inv (h : D.upper.H) (X : D.upper.unitary.R) :
    D.upper.ringUpperConj (D.upperLeviShape P) ((D.ambientAction⁻¹) h) X =
      D.matrixAction.symm
        (D.upper.ringUpperConj (D.upperLeviShape P) h (D.matrixAction X)) := by
  rw [SimilitudeModel.ringUpperConj_apply, SimilitudeModel.ringUpperConj_apply,
    SimilitudeModel.ringConjLinear_apply, SimilitudeModel.ringConjLinear_apply, ← map_inv,
    ambientAction_inv_val, ambientAction_inv_val, ← matrixAction_ringUpperProj, map_mul, map_mul,
    RingEquiv.symm_apply_apply]

theorem toMatrix_ringUpperConj_ambientAction_inv_pow (h : D.upper.H) (m : ℕ) :
    LinearMap.toMatrix D.upperBasis D.upperBasis
        (D.upper.ringUpperConj (D.upperLeviShape P) ((D.ambientAction⁻¹ ^ m) h)) =
      (LinearMap.toMatrix D.upperBasis D.upperBasis
        (D.upper.ringUpperConj (D.upperLeviShape P) h)).map
          ((D.generator⁻¹ ^ m : D.extension.L ≃ₐ[F] D.extension.L)) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, MulAut.one_apply]
    exact Matrix.ext fun i j => rfl
  | succ m ih =>
    rw [pow_succ' D.ambientAction⁻¹, MulAut.mul_apply,
      D.toMatrix_matrixAction_conj _ _ (D.ringUpperConj_ambientAction_inv P _), ih, Matrix.map_map]
    congr 1
    funext x
    rw [Function.comp_apply, pow_succ', AlgEquiv.mul_apply, AlgEquiv.aut_inv]

theorem list_prod_toMatrix_ringUpperConj {h : D.upper.H}
    (hh : h ∈ D.upper.ringDiagUnits (D.upperLeviShape P)) (m : ℕ) :
    ((List.range (m + 1)).map fun i =>
        (LinearMap.toMatrix D.upperBasis D.upperBasis
          (D.upper.ringUpperConj (D.upperLeviShape P) h)).map
            ((D.generator⁻¹ ^ i : D.extension.L ≃ₐ[F] D.extension.L))).prod =
      LinearMap.toMatrix D.upperBasis D.upperBasis
        (D.upper.ringUpperConj (D.upperLeviShape P) (orderedNorm D.ambientAction⁻¹ (m + 1) h)) := by
  induction m with
  | zero =>
    have h1 : orderedNorm D.ambientAction⁻¹ (0 + 1) h = (D.ambientAction⁻¹ ^ 0) h := by
      rw [orderedNorm_succ, orderedNorm_zero, one_mul]
    rw [h1, D.toMatrix_ringUpperConj_ambientAction_inv_pow P h 0, zero_add, List.range_one,
      List.map_singleton, List.prod_singleton]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, ← D.toMatrix_ringUpperConj_ambientAction_inv_pow P h (m + 1),
      ← LinearMap.toMatrix_comp, ← SimilitudeModel.ringUpperConj_mul _ _ _
        (D.ambientAction_inv_pow_mem_ringDiagUnits P (m + 1) hh), ← orderedNorm_succ]

/-- **The twisted Jacobian determinant.** Let `y` and `c` be block-diagonal units of `R_L` and
`γ` a unit of `R_F` with `N(y) = c⁻¹ γ c`, where `N` is the ordered norm along the generator and
`γ` is extended to `R_L`. The `F`-determinant of `1 - Ad(y⁻¹) ∘ θ⁻¹ ∘ π_L` on `R_L` equals the
`F`-determinant of `1 - Ad(γ⁻¹) ∘ π_F` on `R_F`. -/
theorem det_id_sub_twistedUpper_eq {y c : D.upper.H} (γ : D.base.H)
    (hy : y ∈ D.upper.ringDiagUnits (D.upperLeviShape P))
    (hc : c ∈ D.upper.ringDiagUnits (D.upperLeviShape P))
    (hN : orderedNorm D.ambientAction D.degree y = c⁻¹ * D.ambientExtend γ * c) :
    LinearMap.det (LinearMap.id -
        ((D.upper.ringConjLinear y⁻¹).restrictScalars F ∘ₗ D.matrixActionSymmLinear) ∘ₗ
          (D.upper.ringUpperProj (D.upperLeviShape P)).restrictScalars F) =
      LinearMap.det (LinearMap.id - D.base.ringConjLinear γ⁻¹ ∘ₗ D.base.ringUpperProj P) := by
  classical
  have hpos := D.cyclic.pos
  have : Nontrivial D.extension.L :=
    Module.nontrivial_of_finrank_pos (R := F) (by rw [D.cyclic.2.1]; exact hpos)
  set PL := D.upperLeviShape P
  have hop : ((D.upper.ringConjLinear y⁻¹).restrictScalars F ∘ₗ D.matrixActionSymmLinear) ∘ₗ
      (D.upper.ringUpperProj PL).restrictScalars F =
      (D.upper.ringUpperConj PL y⁻¹).restrictScalars F ∘ₗ D.matrixActionSymmLinear := by
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, matrixActionSymmLinear_apply,
      matrixActionSymmLinear_apply, matrixAction_symm_ringUpperProj,
      SimilitudeModel.ringUpperConj_apply]
  rw [hop]
  apply (algebraMap F D.extension.L).injective
  rw [D.algebraMap_det_id_sub_comp_matrixActionSymm]
  obtain ⟨m, hm⟩ : ∃ m, D.degree = m + 1 := ⟨D.degree - 1, by omega⟩
  rw [hm, D.list_prod_toMatrix_ringUpperConj P (inv_mem hy) m, ← hm,
    orderedNorm_inv_inv_of_pow_eq_one _ hpos D.ambientAction_period, hN]
  have hz : y⁻¹ * (c⁻¹ * D.ambientExtend γ * c)⁻¹ * y =
      (c * y)⁻¹ * D.ambientExtend γ⁻¹ * (c * y) := by
    rw [map_inv]
    group
  have hcy : c * y ∈ D.upper.ringDiagUnits PL := mul_mem hc hy
  rw [hz, SimilitudeModel.ringUpperConj_conj _ _ hcy, ← LinearMap.toMatrix_id D.upperBasis,
    ← map_sub, LinearMap.det_toMatrix]
  have hsub : (LinearMap.id - (D.upper.ringConjEquiv (c * y)).symm.toLinearMap ∘ₗ
      D.upper.ringUpperConj PL (D.ambientExtend γ⁻¹) ∘ₗ
        (D.upper.ringConjEquiv (c * y)).toLinearMap :
          D.upper.unitary.R →ₗ[D.extension.L] D.upper.unitary.R) =
      (D.upper.ringConjEquiv (c * y)).symm.toLinearMap ∘ₗ
        (LinearMap.id - D.upper.ringUpperConj PL (D.ambientExtend γ⁻¹)) ∘ₗ
          (D.upper.ringConjEquiv (c * y)).toLinearMap := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [hsub, SimilitudeModel.det_ringConjLinear_conj]
  refine D.det_eq_algebraMap_det _ _ fun X => ?_
  rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply,
    SimilitudeModel.ringUpperConj_apply, map_sub, ← matrixExtend_ringUpperProj,
    ← matrixExtend_ringConjLinear, LinearMap.comp_apply]

/-! ### The modulus determinant -/

theorem ringUpperConjExtend_ambientAction (h : D.upper.H) :
    (D.upper.ringUpperConjExtend (D.upperLeviShape P) (D.ambientAction h)).restrictScalars F =
      D.matrixActionLinearEquiv.toLinearMap ∘ₗ
        (D.upper.ringUpperConjExtend (D.upperLeviShape P) h).restrictScalars F ∘ₗ
          D.matrixActionLinearEquiv.symm.toLinearMap := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
    matrixActionLinearEquiv_apply, matrixActionLinearEquiv_symm_apply,
    SimilitudeModel.ringUpperConjExtend_apply, SimilitudeModel.ringUpperConjExtend_apply,
    SimilitudeModel.ringConjLinear_apply, SimilitudeModel.ringConjLinear_apply, ← map_inv,
    ambientAction_val, ambientAction_val, ← matrixAction_symm_ringUpperProj, map_add, map_sub,
    map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem det_ringUpperConjExtend_ambientAction_pow (h : D.upper.H) (m : ℕ) :
    LinearMap.det ((D.upper.ringUpperConjExtend (D.upperLeviShape P)
        ((D.ambientAction ^ m) h)).restrictScalars F) =
      LinearMap.det ((D.upper.ringUpperConjExtend (D.upperLeviShape P) h).restrictScalars F) := by
  induction m with
  | zero => rw [pow_zero, MulAut.one_apply]
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply, ringUpperConjExtend_ambientAction, LinearMap.det_conj, ih]

theorem det_ringUpperConjExtend_orderedNorm {h : D.upper.H}
    (hh : h ∈ D.upper.ringDiagUnits (D.upperLeviShape P)) (m : ℕ) :
    LinearMap.det ((D.upper.ringUpperConjExtend (D.upperLeviShape P)
        (orderedNorm D.ambientAction m h)).restrictScalars F) =
      LinearMap.det ((D.upper.ringUpperConjExtend (D.upperLeviShape P) h).restrictScalars F) ^ m := by
  induction m with
  | zero =>
    rw [orderedNorm_zero, pow_zero]
    have h1 : D.upper.ringUpperConjExtend (D.upperLeviShape P) 1 = LinearMap.id := by
      refine LinearMap.ext fun X => ?_
      rw [SimilitudeModel.ringUpperConjExtend_apply, SimilitudeModel.ringConjLinear_one,
        LinearMap.id_apply, LinearMap.id_apply, add_sub_cancel]
    rw [h1, LinearMap.restrictScalars_id, LinearMap.det_id]
  | succ m ih =>
    rw [orderedNorm_succ, SimilitudeModel.ringUpperConjExtend_mul _ _ _
      (D.ambientAction_pow_mem_ringDiagUnits P m hh), LinearMap.restrictScalars_comp,
      LinearMap.det_comp, ih, det_ringUpperConjExtend_ambientAction_pow, pow_succ]

/-- **The modulus determinant.** Under the hypotheses of `det_id_sub_twistedUpper_eq`, the
`d`-th power of the `F`-determinant of `Ad(y) ∘ π_L + (1 - π_L)` on `R_L` equals the `d`-th power
of the `F`-determinant of `Ad(γ) ∘ π_F + (1 - π_F)` on `R_F`. -/
theorem det_ringUpperConjExtend_pow_eq {y c : D.upper.H} (γ : D.base.H)
    (hy : y ∈ D.upper.ringDiagUnits (D.upperLeviShape P))
    (hc : c ∈ D.upper.ringDiagUnits (D.upperLeviShape P))
    (hN : orderedNorm D.ambientAction D.degree y = c⁻¹ * D.ambientExtend γ * c) :
    LinearMap.det ((D.upper.ringUpperConjExtend (D.upperLeviShape P) y).restrictScalars F) ^
        D.degree =
      LinearMap.det (D.base.ringUpperConjExtend P γ) ^ D.degree := by
  rw [← D.det_ringUpperConjExtend_orderedNorm P hy, hN, det_restrictScalars,
    SimilitudeModel.ringUpperConjExtend_conj _ _ hc, SimilitudeModel.det_ringConjLinear_conj,
    D.det_eq_algebraMap_det (D.base.ringUpperConjExtend P γ), norm_algebraMap]
  intro X
  rw [SimilitudeModel.ringUpperConjExtend_apply, SimilitudeModel.ringUpperConjExtend_apply,
    map_add, map_sub, ← matrixExtend_ringUpperProj, ← matrixExtend_ringConjLinear]

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
