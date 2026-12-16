import Langlands.Endoscopy.Real.RealEllipticConnectedStatement

/-! # The two odd orthogonal spaces of a twisted sign element -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes

namespace EllipticInvolution

variable {m : ℕ}

abbrev Pos (r : PairSigns m) := {i : Fin m // r (some i) = 1}
abbrev NegIdx (r : PairSigns m) := {i : Fin m // r (some i) ≠ 1}
abbrev OddSpace (I : Type) := (I → ℂ × ℂ) × ℂ

def form {I : Type} [Fintype I] (c : ℂ) (x y : OddSpace I) : ℂ :=
  (∑ i, ((x.1 i).1 * (y.1 i).2 + (x.1 i).2 * (y.1 i).1)) + 2 * c * x.2 * y.2

def sign (r : PairSigns m) (i : Half m) : ℂ := (ellipticSigns m r i).val

theorem sign_sq (r : PairSigns m) (i : Half m) : sign r i * sign r i = 1 := by
  change ((↑(r i) : ℤ) : ℂ) * ((↑(r i) : ℤ) : ℂ) = 1
  rcases Int.units_eq_one_or (r i) with h | h <;> simp [h]

theorem sign_ne_zero (r : PairSigns m) (i : Half m) : sign r i ≠ 0 :=
  (ellipticSigns m r i).ne_zero

/-- The operator representing the sign element times the exchange of the last pair. -/
def twist (r : PairSigns m) : Pairs m ≃ₗ[ℂ] Pairs m :=
  (lastSwap m).trans (scale (ellipticSigns m r))

theorem twist_apply (r : PairSigns m) (x : Pairs m) (i : Half m) :
    twist r x i = sign r i • (lastSwap m x i) := by
  have h : (ellipticSigns m r i)⁻¹ = ellipticSigns m r i := congrFun (ellipticSigns_inv r) i
  change ((ellipticSigns m r i).val * (lastSwap m x i).1,
    ((ellipticSigns m r i)⁻¹).val * (lastSwap m x i).2) = _
  rw [h]
  rfl

theorem twist_isometry (r : PairSigns m) (x y : Pairs m) :
    cross (twist r x) (twist r y) = cross x y :=
  (cross_scale _ _ _).trans (cross_lastSwap x y)

/-- The two final coordinates are the coefficients of `(1,c)` and `(1,-c)` with
`c` the last sign. Both types of ordinary pairs retain their order. -/
def decompose (r : PairSigns m) :
    Pairs m ≃ₗ[ℂ] OddSpace (Pos r) × OddSpace (NegIdx r) where
  toFun x := ((fun i => x (some i.val), ((x none).1 + sign r none * (x none).2) / 2),
    (fun i => x (some i.val), ((x none).1 - sign r none * (x none).2) / 2))
  invFun z i := match i with
    | some j => if h : r (some j) = 1 then z.1.1 ⟨j,h⟩ else z.2.1 ⟨j,h⟩
    | none => (z.1.2 + z.2.2, sign r none * (z.1.2 - z.2.2))
  left_inv x := by
    funext i
    cases i with
    | some j => dsimp only; split <;> rfl
    | none =>
      apply Prod.ext
      · dsimp; ring
      · dsimp; linear_combination (x none).2 * sign_sq r none
  right_inv z := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) ?_) (Prod.ext (funext fun i => ?_) ?_)
    · dsimp; rw [dite_eq_left i.property]
    · dsimp; linear_combination ((z.1.2 - z.2.2) / 2) * sign_sq r none
    · dsimp; rw [dite_eq_right i.property]
    · dsimp; linear_combination ((z.2.2 - z.1.2) / 2) * sign_sq r none
  map_add' x y := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;> simp <;> ring
  map_smul' a x := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;> simp <;> ring

theorem diagonal (r : PairSigns m) (x : Pairs m) :
    decompose r (twist r x) = ((decompose r x).1, -(decompose r x).2) := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) ?_) (Prod.ext (funext fun i => ?_) ?_)
  · change twist r x (some i.val) = x (some i.val)
    rw [twist_apply, show sign r (some i.val) = 1 by
      change ((↑(r (some i.val)) : ℤ) : ℂ) = 1
      simp [i.property], one_smul]
    rfl
  · simp only [decompose, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, twist_apply,
      lastSwap, Prod.smul_fst, Prod.smul_snd, Prod.fst_swap, Prod.snd_swap, smul_eq_mul]
    linear_combination ((x none).1 / 2) * sign_sq r none
  · change twist r x (some i.val) = -(x (some i.val))
    rw [twist_apply, show sign r (some i.val) = -1 by
      change ((↑(r (some i.val)) : ℤ) : ℂ) = -1
      simp [(Int.units_eq_one_or _).resolve_left i.property], neg_one_smul]
    rfl
  · simp only [decompose, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, twist_apply,
      lastSwap, Prod.smul_fst, Prod.smul_snd, Prod.fst_swap, Prod.snd_swap, smul_eq_mul,
      Prod.snd_neg]
    linear_combination -((x none).1 / 2) * sign_sq r none

theorem split_cross (r : PairSigns m) (x y : Pairs m) :
    cross x y = form (sign r none) (decompose r x).1 (decompose r y).1 +
      form (-sign r none) (decompose r x).2 (decompose r y).2 := by
  rw [cross, Fintype.sum_option, ← Fintype.sum_subtype_add_sum_subtype
    (fun i : Fin m => r (some i) = 1)]
  simp only [form, decompose, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination -((x none).1 * (y none).2 + (x none).2 * (y none).1) * sign_sq r none

theorem dimension (I : Type) [Fintype I] :
    Module.finrank ℂ (OddSpace I) = 2 * Fintype.card I + 1 := by
  simp [OddSpace, Module.finrank_prod, Module.finrank_pi_fintype, mul_comm]

theorem dimensions (r : PairSigns m) :
    Module.finrank ℂ (OddSpace (Pos r)) = 2 * EllipticSum.positive r + 1 ∧
    Module.finrank ℂ (OddSpace (NegIdx r)) = 2 * EllipticConnected.negative r + 1 :=
  ⟨dimension _, dimension _⟩

theorem twist_det (r : PairSigns m) : LinearEquiv.det (twist r) = -1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_conj _ (decompose r)]
  have h : (decompose r).toLinearMap ∘ₗ (twist r).toLinearMap ∘ₗ (decompose r).symm.toLinearMap =
      LinearMap.prodMap (LinearMap.id : Module.End ℂ (OddSpace (Pos r)))
        ((-1 : ℂ) • (LinearMap.id : Module.End ℂ (OddSpace (NegIdx r)))) := by
    apply LinearMap.ext
    intro x
    change decompose r (twist r ((decompose r).symm x)) = (x.1, (-1 : ℂ) • x.2)
    rw [diagonal, LinearEquiv.apply_symm_apply, neg_one_smul]
  rw [h, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
    dimension, pow_succ, pow_mul]
  simp

theorem twist_twice (r : PairSigns m) (x : Pairs m) : twist r (twist r x) = x := by
  apply (decompose r).injective
  rw [diagonal, diagonal]
  simp

theorem projections (r : PairSigns m) (x : Pairs m) :
    decompose r ((2 : ℂ)⁻¹ • (x + twist r x)) = ((decompose r x).1, 0) ∧
    decompose r ((2 : ℂ)⁻¹ • (x - twist r x)) = (0, (decompose r x).2) := by
  rw [map_smul, map_smul, map_add, map_sub, diagonal]
  simp [Prod.ext_iff, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀]

theorem fixed_iff (r : PairSigns m) (x : Pairs m) :
    twist r x = x ↔ (decompose r x).2 = 0 := by
  rw [← (decompose r).injective.eq_iff, diagonal, Prod.ext_iff]
  simp [neg_eq_self]

theorem negated_iff (r : PairSigns m) (x : Pairs m) :
    twist r x = -x ↔ (decompose r x).1 = 0 := by
  rw [← (decompose r).injective.eq_iff, diagonal, map_neg, Prod.ext_iff]
  simp
  rw [eq_comm, neg_eq_self]

theorem orthogonal {r : PairSigns m} {x y : Pairs m} (hx : twist r x = x)
    (hy : twist r y = -y) : cross x y = 0 := by
  rw [split_cross r, (fixed_iff r x).mp hx, (negated_iff r y).mp hy]
  simp [form]

/-- Preserve the bilinear form on the full vector space. -/
def isometries {V : Type} [AddCommGroup V] [Module ℂ V] (B : V → V → ℂ) :
    Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' := by intro x y; rfl
  mul_mem' {a b} ha hb x y := (ha (b x) (b y)).trans (hb x y)
  inv_mem' {a} ha x y := by
    change B (a.symm x) (a.symm y) = _
    simpa only [LinearEquiv.apply_symm_apply] using (ha (a.symm x) (a.symm y)).symm

abbrev plus (r : PairSigns m) := isometries (form (I := Pos r) (sign r none))
abbrev minus (r : PairSigns m) := isometries (form (I := NegIdx r) (-sign r none))

/-- Opposite components of the two orthogonal groups cannot be paired. -/
def blocks (r : PairSigns m) : Subgroup (plus r × minus r) :=
  (((LinearEquiv.det.comp (plus r).subtype).comp (MonoidHom.fst _ _)) *
    ((LinearEquiv.det.comp (minus r).subtype).comp (MonoidHom.snd _ _))).ker

/-- The ambient special orthogonal centralizer in the isotropic coordinates. -/
def centralizer (r : PairSigns m) : Subgroup (Pairs m ≃ₗ[ℂ] Pairs m) :=
  isometries cross ⊓ LinearEquiv.det.ker ⊓ Subgroup.centralizer {twist r}

end EllipticInvolution

open EllipticInvolution

/-- Restriction and orthogonal sum identify the centralizer with the determinant-one
subgroup of the two odd orthogonal groups. -/
def RealEllipticInvolutionStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m), ∃ e : blocks r ≃* centralizer r,
    ∀ (g : blocks r) (x : Pairs m), decompose r ((e g).val x) =
      (g.val.1.val (decompose r x).1, g.val.2.val (decompose r x).2)


end Langlands.Endoscopy.Real
