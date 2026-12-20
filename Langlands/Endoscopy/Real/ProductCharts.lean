import Langlands.Endoscopy.Real.ProductGlobalization

/-! # Coordinate transport for the mixed real forms -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

variable {F L : Type*} [Field F] [Field L] (e : F ≃+* L)
  {K : Type*} [Field K] [NumberField.IsTotallyReal K]

namespace SplitChart

open SplitBC GeneralLinear
variable (b : Family) (p : ℕ)

private theorem gram_map : e.toRingHom.mapMatrix (gram b p F) = gram b p L := by
  ext i j
  change e (gram b p F i j) = _
  simp [gram, apply_ite e]

private def transport (g : points b p F) : points b p L := by
  refine ⟨Matrix.GeneralLinearGroup.map e.toRingHom g.val, ?_⟩
  have h : g.val ∈ points b p F := g.property
  change Matrix.GeneralLinearGroup.map e.toRingHom g.val ∈ points b p L
  simp only [SplitBC.points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id,
    Matrix.map_id] at h ⊢
  constructor
  · have h' := congrArg e.toRingHom.mapMatrix h.1
    rw [map_mul, map_mul, gram_map] at h'
    exact h'
  · have hd := h.2
    split_ifs at hd ⊢
    · rw [MonoidHom.mem_ker] at hd ⊢
      apply Units.ext
      change (e.mapMatrix g.val.val).det = 1
      rw [← e.map_det, show g.val.val.det = 1 from congrArg Units.val hd, map_one]
    · exact Subgroup.mem_top _

private theorem transport_symm (g : points b p F) :
    transport e.symm b p (transport e b p g) = g := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact e.symm_apply_apply _

/-- Entrywise base change of the split symplectic and odd orthogonal groups. -/
def equiv : points b p F ≃* points b p L where
  toFun := transport e b p
  invFun := transport e.symm b p
  left_inv := transport_symm e b p
  right_inv := transport_symm e.symm b p
  map_mul' x y := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map e.toRingHom) x.val y.val)

def canonical (v : NumberField.InfinitePlace K) : SplitChart v b p where
  iso := equiv (realChart v) b p
  entries _ _ _ := rfl

end SplitChart

namespace EvenChart

open EvenOrthogonal

variable (m : ℕ) (a : Lˣ) {d : Fˣ} {t : Lˣ}

/-- Change only the trace-zero direction of the last plane. -/
def factor (i : Index m) : L := if i = .inr none then a else 1

theorem factor_ne_zero (i : Index m) : factor m a i ≠ 0 := by
  unfold factor
  split
  · exact a.ne_zero
  · exact one_ne_zero

local instance invPair (e : F ≃+* L) : RingHomInvPair e.toRingHom e.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv e
local instance symmInvPair (e : F ≃+* L) : RingHomInvPair e.symm.toRingHom e.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm e

/-- The semilinear coordinate map carrying the form at `d` to the one at `t`
when `a² t` is the image of `d`. -/
def space : Space m F ≃ₛₗ[e.toRingHom] Space m L where
  toFun x i := factor m a i * e (x i)
  invFun y i := e.symm ((factor m a i)⁻¹ * y i)
  left_inv x := by
    funext i
    dsimp only
    rw [inv_mul_cancel_left₀ (factor_ne_zero m a i), e.symm_apply_apply]
  right_inv y := by
    funext i
    dsimp only
    rw [e.apply_symm_apply, mul_inv_cancel_left₀ (factor_ne_zero m a i)]
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp [mul_left_comm]

theorem space_apply (x : Space m F) (i : Index m) :
    space e m a x i = factor m a i * e (x i) := rfl

theorem pairing_space (h : (a : L) ^ 2 * t = e d) (x y : Space m F) :
    pairing m t (space e m a x) (space e m a y) = e (pairing m d x y) := by
  change pairing m t (fun i => factor m a i * e (x i))
    (fun i => factor m a i * e (y i)) = _
  simp [pairing, factor, map_sum, ← h, map_ofNat]
  left
  ring

variable (h : (a : L) ^ 2 * t = e d)

/-- Conjugation by the semilinear coordinate map on the full isometry groups. -/
def fullEquiv (h : (a : L) ^ 2 * t = e d) : full m d ≃* full m t where
  toFun g := ⟨(space e m a).symm.trans (g.val.trans (space e m a)), by
    intro x y
    change pairing m t (space e m a (g.val ((space e m a).symm x)))
      (space e m a (g.val ((space e m a).symm y))) = pairing m t x y
    have hg : ∀ v w, pairing m d (g.val v) (g.val w) = pairing m d v w := g.property
    rw [pairing_space e m a h, hg, ← pairing_space e m a h,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩
  invFun g := ⟨(space e m a).trans (g.val.trans (space e m a).symm), by
    intro x y
    change pairing m d ((space e m a).symm (g.val (space e m a x)))
      ((space e m a).symm (g.val (space e m a y))) = pairing m d x y
    have hg : ∀ v w, pairing m t (g.val v) (g.val w) = pairing m t v w := g.property
    apply e.injective
    rw [← pairing_space e m a h, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, hg, pairing_space e m a h]⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  map_mul' g k := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    simp only [Subgroup.coe_mul, LinearEquiv.trans_apply, LinearEquiv.mul_apply,
      LinearEquiv.symm_apply_apply]

theorem space_single (j : Index m) : space e m a (Pi.single j 1) =
    factor m a j • (Pi.single j 1 : Space m L) := by
  funext i
  rw [space_apply, Pi.smul_apply]
  by_cases h : i = j <;> simp [h]

theorem fullEquiv_entries (g : full m d) (i j : Index m) :
    matrix (fullEquiv e m a h g) i j * factor m a j =
      factor m a i * e (matrix g i j) := by
  have hc : (fullEquiv e m a h g).val (space e m a (Pi.single j 1)) =
      space e m a (g.val (Pi.single j 1)) := by
    change space e m a (g.val ((space e m a).symm (space e m a _))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [space_single, map_smul] at hc
  rw [mul_comm]
  exact congrFun hc i

theorem fullEquiv_det (g : full m d) :
    (det m t (fullEquiv e m a h g) : L) = e (det m d g) := by
  let D := Matrix.diagonal (factor m a)
  have hm : matrix (fullEquiv e m a h g) * D = D * e.mapMatrix (matrix g) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact fullEquiv_entries e m a h g i j
  have hd : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => factor_ne_zero m a i
  have he := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm D.det, ← e.map_det,
    matrix, matrix, LinearMap.det_toMatrix', LinearMap.det_toMatrix',
    ← LinearEquiv.coe_det, ← LinearEquiv.coe_det] at he
  exact mul_right_cancel₀ hd he

theorem det_one_iff (g : full m d) :
    det m t (fullEquiv e m a h g) = 1 ↔ det m d g = 1 := by
  rw [← Units.val_inj, fullEquiv_det, Units.val_one, ← map_one e, e.injective.eq_iff]
  exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

/-- Restrict transport of full isometries to the determinant-one groups. -/
def equiv (h : (a : L) ^ 2 * t = e d) : special m d ≃* special m t where
  toFun g := ⟨fullEquiv e m a h g.val, (det_one_iff e m a h g.val).mpr g.property⟩
  invFun g := ⟨(fullEquiv e m a h).symm g.val, (det_one_iff e m a h _).mp (by
    rw [MulEquiv.apply_symm_apply]; exact g.property)⟩
  left_inv g := Subtype.ext ((fullEquiv e m a h).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((fullEquiv e m a h).apply_symm_apply g.val)
  map_mul' x y := Subtype.ext (map_mul (fullEquiv e m a h) x.val y.val)

def ofScale (v : NumberField.InfinitePlace K) (δ : Kˣ) (t a : ℝˣ)
    (h : a ^ 2 * t = Units.map (realChart v).toMonoidHom
      (Units.map (algebraMap K v.Completion).toMonoidHom δ)) : EvenChart v m δ t where
  scale := a
  square := h
  iso := equiv (realChart v) m a (show (a : ℝ) ^ 2 * t = realChart v
    ((Units.map (algebraMap K v.Completion).toMonoidHom δ : v.Completionˣ) : v.Completion)
      from congrArg Units.val h)
  entries g i j := fullEquiv_entries _ _ _ _ g.val i j

end EvenChart
/-- The real image of a nonzero element of the base field. -/
def realUnit (v : NumberField.InfinitePlace K) : Kˣ →* ℝˣ :=
  (Units.map (realChart v).toMonoidHom).comp
    (Units.map (algebraMap K v.Completion).toMonoidHom)

/-- The real representative of the product of the determinant signs. -/
def Shape.realSign (s : Shape) : ℝˣ := if s.eta = 1 then 1 else -1

namespace RealIdentification

variable (s : Shape) (δ : Kˣ) (v : NumberField.InfinitePlace K)

def ofPositive (h : Even s.NO → 0 < ((realUnit v δ / s.realSign : ℝˣ) : ℝ)) :
    RealIdentification s δ v where
  symplecticSide := SplitChart.canonical _ _ v
  odd _ := SplitChart.canonical _ _ v
  even he := by
    let x := realUnit v δ / s.realSign
    let a := Units.mk0 (Real.sqrt (x : ℝ)) (Real.sqrt_pos.mpr (h he)).ne'
    have ha : a ^ 2 = x := Units.ext (Real.sq_sqrt (h he).le)
    exact EvenChart.ofScale _ v δ s.realSign a
      ((congrArg (· * s.realSign) ha).trans (div_mul_cancel _ _))

theorem nonempty_iff : Nonempty (RealIdentification s δ v) ↔
    (Even s.NO → 0 < ((realUnit v δ / s.realSign : ℝˣ) : ℝ)) := by
  refine ⟨?_, fun h => ⟨ofPositive s δ v h⟩⟩
  rintro ⟨c⟩ he
  have ha : realUnit v δ / s.realSign = (c.even he).scale ^ 2 :=
    div_eq_iff_eq_mul.mpr (c.even he).square.symm
  rw [ha, Units.val_pow_eq_pow_val]
  exact sq_pos_of_ne_zero (Units.ne_zero _)

end RealIdentification
end Langlands.Endoscopy.Real.ProductGlobalization
