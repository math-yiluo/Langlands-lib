import Langlands.BaseChange.RegularCommutantBaseChange
import Langlands.LocalField.LocalFieldData
import Langlands.LocalField.RingEquivTransport
import Langlands.Shimura.Levels
import Langlands.Shimura.Unitary.UnitaryTwistedNorm
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Unramified unitary data over local fields -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.TraceFormula Topology
open scoped Matrix WithZero

namespace Langlands.BaseChange.Unitary

universe u v

/-- The subfield fixed by a field automorphism. -/
abbrev fixedField {B : Type v} [Field B] (c : B ≃+* B) : Subfield B :=
  c.toRingHom.eqLocusField (RingHom.id B)

/-- The extension of the fixed field has degree two and ramification index one.
The latter says that the fixed field contains a uniformizer of the top field. -/
def IsUnramifiedQuadratic {B : Type v} [Field B] (T : LocalFieldData B) (c : B ≃+* B) : Prop :=
  Module.finrank (fixedField c) B = 2 ∧
    ∃ π : fixedField c, T.discreteValuation (π : B) = WithZero.exp (-1)

/-- Local matrix coordinates for an unramified unitary group of rank parameter `n`.
The involution of the index set allows quadratic field factors and exchanged pairs. -/
structure UnramifiedUnitaryDatum (n : ℕ) where
  W : Type u
  [finite : Finite W]
  bar : W → W
  bar_involutive : Function.Involutive bar
  B : W → Type v
  [field : ∀ w, Field (B w)]
  [charZero : ∀ w, CharZero (B w)]
  localData : ∀ w, LocalFieldData (B w)
  c : ∀ w, B (bar w) ≃+* B w
  continuous_c : ∀ w, @Continuous _ _ (localData (bar w)).topology (localData w).topology (c w)
  continuous_c_symm : ∀ w,
    @Continuous _ _ (localData w).topology (localData (bar w)).topology (c w).symm
  c_involutive : ∀ (x : ∀ w, B w) w, c w (c (bar w) (x (bar (bar w)))) = x w
  unramified : ∀ (w) (h : bar w = w),
    IsUnramifiedQuadratic (localData w) ((RingEquiv.cast h.symm).trans (c w))
  J : ∀ w, (Matrix (Fin n) (Fin n) (localData w).Integers)ˣ
  J_hermitian : ∀ w i j, c w ((J (bar w)).val j i : B (bar w)) = ((J w).val i j : B w)

namespace UnramifiedUnitaryDatum

attribute [instance] finite field charZero

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)

instance (w : D.W) : TopologicalSpace (D.B w) := (D.localData w).topology
instance (w : D.W) : ValuativeRel (D.B w) := (D.localData w).valuativeRel
instance (w : D.W) : IsNonarchimedeanLocalField (D.B w) := (D.localData w).localField

/-- The field automorphism at a fixed index. -/
abbrev fixedConj (w : D.W) (h : D.bar w = w) : D.B w ≃+* D.B w :=
  (RingEquiv.cast h.symm).trans (D.c w)

/-- The matrix product algebra. -/
abbrev R := ∀ w : D.W, Matrix (Fin n) (Fin n) (D.B w)

/-- The linear group, with the topology on units inherited from value and inverse. -/
abbrev H := (D.R)ˣ

/-- The form matrix regarded as a unit over the component field. -/
def form (w : D.W) : (Matrix (Fin n) (Fin n) (D.B w))ˣ :=
  Units.map (RingHom.mapMatrix (D.localData w).Integers.subtype).toMonoidHom (D.J w)

/-- Transposition followed by coefficient conjugation and exchange of indices. -/
def conjugateTranspose : D.R →+ D.R where
  toFun x w := ((D.c w).mapMatrix (x (D.bar w))ᵀ)
  map_zero' := by funext w; simp
  map_add' x y := by
    funext w
    change (D.c w).mapMatrix (x (D.bar w) + y (D.bar w))ᵀ =
      (D.c w).mapMatrix (x (D.bar w))ᵀ + (D.c w).mapMatrix (y (D.bar w))ᵀ
    rw [Matrix.transpose_add, map_add]

@[simp] theorem conjugateTranspose_apply (x : D.R) (w : D.W) (i j : Fin n) :
    D.conjugateTranspose x w i j = D.c w (x (D.bar w) j i) := rfl

private theorem conjugateTranspose_one : D.conjugateTranspose 1 = 1 := by
  funext w
  change (D.c w).mapMatrix ((1 : Matrix (Fin n) (Fin n) (D.B (D.bar w)))ᵀ) = 1
  rw [Matrix.transpose_one, map_one]

private theorem conjugateTranspose_mul (x y : D.R) :
    D.conjugateTranspose (x * y) = D.conjugateTranspose y * D.conjugateTranspose x := by
  funext w
  change (D.c w).mapMatrix (x (D.bar w) * y (D.bar w))ᵀ =
    (D.c w).mapMatrix (y (D.bar w))ᵀ * (D.c w).mapMatrix (x (D.bar w))ᵀ
  rw [Matrix.transpose_mul, map_mul]

private theorem conjugateTranspose_conjugateTranspose (x : D.R) :
    D.conjugateTranspose (D.conjugateTranspose x) = x := by
  funext w i j
  exact D.c_involutive (fun v => x v i j) w

private def forms : D.H := MulEquiv.piUnits.symm (D.form)

private theorem conjugateTranspose_form : D.conjugateTranspose (D.forms : D.R) = D.forms := by
  funext w i j
  exact D.J_hermitian w i j

private theorem conjugateTranspose_form_inv :
    D.conjugateTranspose (D.forms⁻¹ : D.H).val = (D.forms⁻¹ : D.H).val := by
  have h := congrArg D.conjugateTranspose D.forms.inv_mul
  rw [D.conjugateTranspose_mul, D.conjugateTranspose_form, D.conjugateTranspose_one] at h
  calc
    _ = (D.forms⁻¹ : D.H).val * (D.forms.val * D.conjugateTranspose (D.forms⁻¹ : D.H).val) := by
      rw [← mul_assoc, D.forms.inv_mul, one_mul]
    _ = _ := by rw [h, mul_one]

/-- The adjoint involution `x ↦ J · c(xᵀ) · J⁻¹`, linear over `ℚ`. -/
def involution : AlgebraInvolution ℚ D.R where
  linear := AddMonoidHom.toRatLinearMap
    { toFun := fun x => D.forms.val * D.conjugateTranspose x * (D.forms⁻¹ : D.H).val
      map_zero' := by simp
      map_add' := by intro x y; simp [mul_add, add_mul] }
  map_one := by
    change D.forms.val * D.conjugateTranspose 1 * (D.forms⁻¹ : D.H).val = 1
    rw [D.conjugateTranspose_one, mul_one, D.forms.mul_inv]
  map_mul x y := by
    change D.forms.val * D.conjugateTranspose (x * y) * (D.forms⁻¹ : D.H).val =
      (D.forms.val * D.conjugateTranspose y * (D.forms⁻¹ : D.H).val) *
        (D.forms.val * D.conjugateTranspose x * (D.forms⁻¹ : D.H).val)
    rw [D.conjugateTranspose_mul]
    symm
    calc
      _ = D.forms.val * (D.conjugateTranspose y *
          ((D.forms⁻¹ : D.H).val * D.forms.val) * D.conjugateTranspose x) *
            (D.forms⁻¹ : D.H).val := by noncomm_ring
      _ = _ := by rw [D.forms.inv_mul, mul_one]
  involutive x := by
    change D.forms.val * D.conjugateTranspose
        (D.forms.val * D.conjugateTranspose x * (D.forms⁻¹ : D.H).val) *
          (D.forms⁻¹ : D.H).val = x
    rw [D.conjugateTranspose_mul, D.conjugateTranspose_mul, D.conjugateTranspose_form,
      D.conjugateTranspose_form_inv, D.conjugateTranspose_conjugateTranspose]
    rw [← mul_assoc D.forms.val, D.forms.mul_inv, one_mul, mul_assoc, D.forms.mul_inv, mul_one]

theorem involution_apply (x : D.R) (w : D.W) :
    D.involution x w = (D.form w).val * D.conjugateTranspose x w * ((D.form w)⁻¹).val := rfl

/-- The involution on the topological matrix algebra is continuous. -/
theorem continuous_involution : Continuous D.involution := by
  have hc : Continuous D.conjugateTranspose := by
    refine continuous_pi fun w => continuous_matrix fun i j => ?_
    exact (D.continuous_c w).comp ((continuous_apply i).comp
      ((continuous_apply j).comp (continuous_apply (D.bar w))))
  exact (continuous_const.mul hc).mul continuous_const

/-- The automorphism of the linear group obtained by composing adjoint with inversion. -/
abbrev twist : D.H ≃* D.H := D.involution.inverseUnits

@[simp] theorem twist_twist (g : D.H) : D.twist (D.twist g) = g := by
  change D.involution.units (D.involution.units g⁻¹)⁻¹ = g
  rw [← AlgebraInvolution.units_inv, inv_inv, AlgebraInvolution.units_units]

theorem continuous_twist : Continuous D.twist := by
  apply Continuous.of_coeHom_comp (f := D.twist.toMonoidHom)
  exact D.continuous_involution.comp Units.continuous_coe_inv

/-- The fixed subgroup of the twist, realized as the unitary group. -/
abbrev G : Subgroup D.H := D.involution.unitary

theorem mem_G_iff (g : D.H) : g ∈ D.G ↔ D.twist g = g := by
  rw [D.involution.mem_unitary_iff]
  change g.val * D.involution g.val = 1 ↔ D.involution.units g⁻¹ = g
  rw [AlgebraInvolution.units_inv, inv_eq_iff_eq_inv]
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_right (Units.ext h)
  · intro h
    exact congrArg Units.val (show g * D.involution.units g = 1 by rw [h, mul_inv_cancel])

@[simp] theorem twist_coe_G (g : D.G) : D.twist (g : D.H) = g :=
  (D.mem_G_iff g).mp g.property

theorem isClosed_G : IsClosed (D.G : Set D.H) := by
  convert isClosed_eq D.continuous_twist continuous_id using 1
  ext g
  exact D.mem_G_iff g

/-- The order obtained by requiring each matrix entry to be integral. -/
def order : Subring D.R where
  carrier := {x | ∀ w i j, x w i j ∈ (D.localData w).Integers}
  mul_mem' {x y} hx hy w i j := by
    change (∑ k, x w i k * y w k j) ∈ (D.localData w).Integers
    exact sum_mem fun k _ => mul_mem (hx w i k) (hy w k j)
  one_mem' w i j := by
    simp only [Pi.one_apply, Matrix.one_apply]
    split
    · exact one_mem _
    · exact zero_mem _
  add_mem' hx hy w i j := add_mem (hx w i j) (hy w i j)
  zero_mem' w i j := zero_mem _
  neg_mem' hx w i j := neg_mem (hx w i j)

private theorem coe_order :
    (D.order : Set D.R) = Set.pi Set.univ (fun w : D.W =>
    Set.pi (Set.univ : Set (Fin n)) fun _ =>
      Set.pi (Set.univ : Set (Fin n)) fun _ => ((D.localData w).Integers : Set (D.B w))) := by
  apply Set.ext
  intro x
  constructor
  · intro hx w _ i _ j _
    exact hx w i j
  · intro hx w i j
    exact hx w (Set.mem_univ _) i (Set.mem_univ _) j (Set.mem_univ _)

private theorem isOpen_order : IsOpen (D.order : Set D.R) := by
  rw [D.coe_order]
  refine isOpen_set_pi Set.finite_univ fun w _ => ?_
  refine isOpen_set_pi Set.finite_univ fun i _ => ?_
  exact isOpen_set_pi Set.finite_univ fun j _ => Valuation.isOpen_integer

private theorem isCompact_order : IsCompact (D.order : Set D.R) := by
  rw [D.coe_order]
  refine isCompact_univ_pi fun w => ?_
  refine isCompact_univ_pi fun i => ?_
  exact isCompact_univ_pi fun j => IsNonarchimedeanLocalField.isCompact_closedBall (D.B w) 1

private theorem conjugateTranspose_mem_order {x : D.R} (hx : x ∈ D.order) :
    D.conjugateTranspose x ∈ D.order := by
  intro w i j
  change ValuativeRel.valuation (D.B w) (D.c w (x (D.bar w) j i)) ≤ 1
  exact (LocalField.valuation_le_one_map_iff (D.c w) (D.continuous_c w)
    (D.continuous_c_symm w) (x (D.bar w) j i)).mpr (hx (D.bar w) j i)

private theorem form_mem_order : D.forms.val ∈ D.order := fun w i j => ((D.J w).val i j).2

private theorem form_inv_mem_order : (D.forms⁻¹ : D.H).val ∈ D.order :=
  fun w i j => (((D.J w)⁻¹).val i j).2

theorem involution_mem_order {x : D.R} (hx : x ∈ D.order) : D.involution x ∈ D.order :=
  mul_mem (mul_mem D.form_mem_order (D.conjugateTranspose_mem_order hx)) D.form_inv_mem_order

/-- The units of the order, as a compact open subgroup of the linear group. -/
def KH : CompactOpenLevel D.H where
  openSubgroup := ⟨D.order.toSubmonoid.units, Submonoid.isOpen_units D.isOpen_order⟩
  isCompact := Submonoid.units_isCompact D.isCompact_order

@[simp] theorem twist_mem_KH_iff (g : D.H) :
    D.twist g ∈ D.KH.subgroup ↔ g ∈ D.KH.subgroup := by
  have h (x : D.H) (hx : x ∈ D.KH.subgroup) : D.twist x ∈ D.KH.subgroup := by
    exact ⟨D.involution_mem_order hx.2, D.involution_mem_order hx.1⟩
  exact ⟨fun hg => D.twist_twist g ▸ h (D.twist g) hg, h g⟩

/-- The intersection of the unitary group with the units of the order. -/
def KG : CompactOpenLevel D.G where
  openSubgroup := D.KH.openSubgroup.comap D.G.subtype continuous_subtype_val
  isCompact := IsInducing.subtypeVal.isCompact_preimage
    (by simpa only [Subtype.range_coe] using D.isClosed_G) D.KH.isCompact

/-- The quadratic twisted norm, as an element of the linear group. -/
abbrev norm (δ : D.H) : D.H := D.involution.twistedNorm δ

theorem norm_twistedConj (x δ : D.H) :
    D.norm (twistedConj D.twist x δ) = x⁻¹ * D.norm δ * x :=
  D.involution.twistedNorm_twistedConj x δ

/-- Regular semisimplicity in the matrix product. -/
def IsRegularSemisimple (γ : D.H) : Prop := ∀ w, (γ.val w).charpoly.Separable

/-- At a regular semisimple element the centralizer in the product algebra is commutative. -/
theorem commute_of_commute_regular {γ : D.H} (hγ : D.IsRegularSemisimple γ)
    {x y : D.R} (hx : Commute x γ.val) (hy : Commute y γ.val) : Commute x y := by
  funext w
  have h (z : D.R) (hz : Commute z γ.val) : Commute (z w) (γ.val w) := congrFun hz.eq w
  obtain ⟨a, ha⟩ := exists_eq_sum_pow_of_commute (γ.val w) (hγ w) (x w) (h x hx)
  change Commute (x w) (y w)
  rw [ha]
  exact Commute.sum_left _ _ _ fun k _ => ((h y hy).symm.pow_left (k : ℕ)).smul_left (a k)

/-- The ordinary centralizer in the unitary group. -/
abbrev centralizer (γ : D.G) : Subgroup D.G := twistedCentralizer (MonoidHom.id D.G) γ

/-- The twisted centralizer in the linear group. -/
abbrev normTwistedCentralizer (δ : D.H) : Subgroup D.H := twistedCentralizer D.twist δ

/-- The centralizer algebra of the twisted norm. -/
abbrev normCentralizer (δ : D.H) : Subalgebra ℚ D.R := D.involution.normCentralizer δ

/-- The twisted centralizer as the unitary group of the norm centralizer algebra. -/
abbrev twistedCentralizerUnitaryEquiv (δ : D.H) :
    D.normTwistedCentralizer δ ≃* (D.involution.normCentralizerInvolution δ).unitary :=
  D.involution.twistedCentralizerUnitaryEquiv δ

private theorem mem_centralizer_iff {a x : D.G} :
    x ∈ D.centralizer a ↔ Commute (x : D.H) (a : D.H) := by
  rw [centralizer, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => congrArg (fun y : D.G => (y : D.H)) h, fun h => Subtype.ext h.eq⟩

private theorem mem_normTwistedCentralizer_iff {δ y : D.H} :
    y ∈ D.normTwistedCentralizer δ ↔ δ * D.twist y * δ⁻¹ = y := by
  change y⁻¹ * δ * D.twist y = δ ↔ δ * D.twist y * δ⁻¹ = y
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]

private theorem twist_conj_of_commute {γ : D.G} (hγ : D.IsRegularSemisimple (γ : D.H))
    {h d y : D.H}
    (hb : d * D.twist ((MulAut.conj h) γ.val) * d⁻¹ = (MulAut.conj h) γ.val)
    (hy : Commute y γ.val) :
    d * D.twist ((MulAut.conj h) y) * d⁻¹ = (MulAut.conj h) (D.twist y) := by
  have hmap (z : D.H) :
      D.twist ((MulAut.conj h) z) = D.twist h * D.twist z * (D.twist h)⁻¹ := by
    simp only [MulAut.conj_apply, map_mul, map_inv]
  rw [hmap, D.twist_coe_G] at hb
  have hz : Commute (h⁻¹ * d * D.twist h) γ.val := by
    calc
      (h⁻¹ * d * D.twist h) * γ.val =
          h⁻¹ * (d * (D.twist h * γ.val * (D.twist h)⁻¹) * d⁻¹) * (d * D.twist h) := by
            group
      _ = γ.val * (h⁻¹ * d * D.twist h) := by rw [hb, MulAut.conj_apply]; group
  have hsy : Commute (D.twist y) γ.val := by
    simpa only [D.twist_coe_G] using hy.map D.twist
  have he := Commute.units_of_val (D.commute_of_commute_regular hγ hz.units_val hsy.units_val)
  rw [hmap, MulAut.conj_apply]
  calc
    _ = h * ((h⁻¹ * d * D.twist h) * D.twist y) * (D.twist h)⁻¹ * d⁻¹ := by group
    _ = _ := by rw [he.eq]; group

private theorem continuous_conj (h : D.H) : Continuous (MulAut.conj h) :=
  (continuous_const.mul continuous_id).mul continuous_const

private theorem continuous_conj_symm (h : D.H) : Continuous (MulAut.conj h).symm :=
  (continuous_const.mul continuous_id).mul continuous_const

private theorem commute_conj_iff {a b h y : D.H} (hh : (MulAut.conj h) a = b) :
    Commute ((MulAut.conj h) y) b ↔ Commute y a := by
  rw [← hh]
  exact Commute.conj_iff h

/-- Conjugation in the linear group transports ordinary regular centralizers in the
unitary group, even when the conjugating element lies outside the unitary group. -/
def centralizerConj {γ x : D.G} (hγ : D.IsRegularSemisimple (γ : D.H))
    (h : D.H) (hh : (MulAut.conj h) γ.val = x.val) : D.centralizer γ ≃ₜ* D.centralizer x := by
  have hG (y : D.H) (hy : Commute y γ.val) :
      (MulAut.conj h) y ∈ D.G ↔ y ∈ D.G := by
    have hb : (1 : D.H) * D.twist ((MulAut.conj h) γ.val) * 1⁻¹ = (MulAut.conj h) γ.val := by
      simp [hh]
    have he := D.twist_conj_of_commute hγ hb hy
    rw [one_mul, inv_one, mul_one] at he
    rw [D.mem_G_iff, D.mem_G_iff, he]
    exact (MulAut.conj h).injective.eq_iff
  let e (z : D.centralizer γ) : D.centralizer x :=
    have hz := D.mem_centralizer_iff.mp z.property
    ⟨⟨(MulAut.conj h) z.val.val, (hG _ hz).mpr z.val.property⟩,
      D.mem_centralizer_iff.mpr ((commute_conj_iff D hh).mpr hz)⟩
  let f (z : D.centralizer x) : D.centralizer γ :=
    have hz : Commute ((MulAut.conj h).symm z.val.val) γ.val := by
      apply (commute_conj_iff D hh).mp
      simpa only [MulEquiv.apply_symm_apply] using D.mem_centralizer_iff.mp z.property
    ⟨⟨(MulAut.conj h).symm z.val.val,
      (hG _ hz).mp (by simpa only [MulEquiv.apply_symm_apply] using z.val.property)⟩,
      D.mem_centralizer_iff.mpr hz⟩
  exact
    { toFun := e
      invFun := f
      left_inv := fun z => Subtype.ext (Subtype.ext ((MulAut.conj h).symm_apply_apply z.val.val))
      right_inv := fun z => Subtype.ext (Subtype.ext ((MulAut.conj h).apply_symm_apply z.val.val))
      map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul (MulAut.conj h) a.val.val b.val.val))
      continuous_toFun := ((D.continuous_conj h).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _
      continuous_invFun := ((D.continuous_conj_symm h).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _ }

@[simp] theorem centralizerConj_val {γ x : D.G} (hγ : D.IsRegularSemisimple (γ : D.H))
    (h : D.H) (hh : (MulAut.conj h) γ.val = x.val) (z : D.centralizer γ) :
    (D.centralizerConj hγ h hh z).val.val = (MulAut.conj h) z.val.val := rfl

/-- If the twisted norm is conjugate to a regular unitary element, the same conjugation
identifies its ordinary centralizer with the twisted centralizer. -/
def twistedCentralizerConj {γ : D.G} {δ : D.H} (hγ : D.IsRegularSemisimple (γ : D.H))
    (h : D.H) (hh : (MulAut.conj h) γ.val = D.norm δ) :
    D.centralizer γ ≃ₜ* D.normTwistedCentralizer δ := by
  have hb : δ * D.twist ((MulAut.conj h) γ.val) * δ⁻¹ = (MulAut.conj h) γ.val := by
    rw [hh]
    change δ * D.twist (δ * D.twist δ) * δ⁻¹ = δ * D.twist δ
    rw [map_mul, D.twist_twist]
    group
  have hG (y : D.H) (hy : Commute y γ.val) :
      (MulAut.conj h) y ∈ D.normTwistedCentralizer δ ↔ y ∈ D.G := by
    rw [D.mem_normTwistedCentralizer_iff, D.mem_G_iff, D.twist_conj_of_commute hγ hb hy]
    exact (MulAut.conj h).injective.eq_iff
  let e (z : D.centralizer γ) : D.normTwistedCentralizer δ :=
    ⟨(MulAut.conj h) z.val.val, (hG _ (D.mem_centralizer_iff.mp z.property)).mpr z.val.property⟩
  let f (z : D.normTwistedCentralizer δ) : D.centralizer γ :=
    have hz : Commute ((MulAut.conj h).symm z.val) γ.val := by
      apply (commute_conj_iff D hh).mp
      rw [MulEquiv.apply_symm_apply]
      exact ((D.involution.mem_twistedCentralizer_iff_norm δ z.val).mp z.property).1
    ⟨⟨(MulAut.conj h).symm z.val,
      (hG _ hz).mp (by simpa only [MulEquiv.apply_symm_apply] using z.property)⟩,
      D.mem_centralizer_iff.mpr hz⟩
  exact
    { toFun := e
      invFun := f
      left_inv := fun z => Subtype.ext (Subtype.ext ((MulAut.conj h).symm_apply_apply z.val.val))
      right_inv := fun z => Subtype.ext ((MulAut.conj h).apply_symm_apply z.val)
      map_mul' := fun a b => Subtype.ext (map_mul (MulAut.conj h) a.val.val b.val.val)
      continuous_toFun := ((D.continuous_conj h).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((D.continuous_conj_symm h).comp
        continuous_subtype_val).subtype_mk _ |>.subtype_mk _ }

@[simp] theorem twistedCentralizerConj_val {γ : D.G} {δ : D.H}
    (hγ : D.IsRegularSemisimple (γ : D.H)) (h : D.H)
    (hh : (MulAut.conj h) γ.val = D.norm δ) (z : D.centralizer γ) :
    (D.twistedCentralizerConj hγ h hh z).val = (MulAut.conj h) z.val.val := rfl

variable (E : UnramifiedUnitaryDatum.{u, v} n)

/-- Product of two data at the same matrix size, with disjoint union of the index sets. -/
def prod : UnramifiedUnitaryDatum.{u, v} n := by
  let B : D.W ⊕ E.W → Type v := Sum.elim D.B E.B
  letI fields : ∀ w, Field (B w)
    | .inl w => D.field w
    | .inr w => E.field w
  refine
    { W := D.W ⊕ E.W
      bar := Sum.map D.bar E.bar
      bar_involutive := ?_
      B := B
      field := fields
      charZero := fun w => match w with
        | .inl w => D.charZero w
        | .inr w => E.charZero w
      localData := fun w => match w with
        | .inl w => D.localData w
        | .inr w => E.localData w
      c := fun w => match w with
        | .inl w => D.c w
        | .inr w => E.c w
      continuous_c := ?_
      continuous_c_symm := ?_
      c_involutive := ?_
      unramified := ?_
      J := fun w => match w with
        | .inl w => D.J w
        | .inr w => E.J w
      J_hermitian := ?_ }
  · rintro (w | w)
    · exact congrArg Sum.inl (D.bar_involutive w)
    · exact congrArg Sum.inr (E.bar_involutive w)
  · rintro (w | w)
    · exact D.continuous_c w
    · exact E.continuous_c w
  · rintro (w | w)
    · exact D.continuous_c_symm w
    · exact E.continuous_c_symm w
  · intro x
    rintro (w | w)
    · exact D.c_involutive (fun a => x (.inl a)) w
    · exact E.c_involutive (fun a => x (.inr a)) w
  · rintro (w | w) hw
    · have cast_inl {a b : D.W} (h : (Sum.inl a : D.W ⊕ E.W) = Sum.inl b) :
          RingEquiv.cast (R := B) h = RingEquiv.cast (R := D.B) (Sum.inl.inj h) := by
        obtain rfl : a = b := Sum.inl.inj h
        rfl
      exact (congrArg (fun e : D.B w ≃+* D.B (D.bar w) =>
        IsUnramifiedQuadratic (D.localData w) (e.trans (D.c w))) (cast_inl hw.symm)).mpr
          (D.unramified w (Sum.inl.inj hw))
    · have cast_inr {a b : E.W} (h : (Sum.inr a : D.W ⊕ E.W) = Sum.inr b) :
          RingEquiv.cast (R := B) h = RingEquiv.cast (R := E.B) (Sum.inr.inj h) := by
        obtain rfl : a = b := Sum.inr.inj h
        rfl
      exact (congrArg (fun e : E.B w ≃+* E.B (E.bar w) =>
        IsUnramifiedQuadratic (E.localData w) (e.trans (E.c w))) (cast_inr hw.symm)).mpr
          (E.unramified w (Sum.inr.inj hw))
  · rintro (w | w) i j
    · exact D.J_hermitian w i j
    · exact E.J_hermitian w i j

/-- Restriction to the two index families identifies the product's linear group with the
product of the two linear groups. -/
def prodHEquiv : (D.prod E).H ≃ₜ* D.H × E.H := by
  let e : (D.prod E).R ≃ₜ D.R × E.R :=
    @Homeomorph.sumPiEquivProdPi D.W E.W
      (fun w : (D.prod E).W => Matrix (Fin n) (Fin n) ((D.prod E).B w))
      (fun _ : (D.prod E).W => inferInstance)
  exact (Units.mapContinuousMulEquiv (ContinuousMulEquiv.mk' e (fun _ _ => rfl))).trans
    (ContinuousMulEquiv.mk' Homeomorph.prodUnits (map_mul MulEquiv.prodUnits))

theorem prodHEquiv_twist (g : (D.prod E).H) :
    D.prodHEquiv E ((D.prod E).twist g) =
      (D.twist (D.prodHEquiv E g).1, E.twist (D.prodHEquiv E g).2) := by
  apply Prod.ext <;> apply Units.ext <;> funext w <;> rfl

/-- The unitary group of the product is the topological product of the unitary groups. -/
def prodGEquiv : (D.prod E).G ≃ₜ* D.G × E.G := by
  let φ := D.prodHEquiv E
  have hm (g : (D.prod E).H) :
      g ∈ (D.prod E).G ↔ (φ g).1 ∈ D.G ∧ (φ g).2 ∈ E.G := by
    rw [mem_G_iff, mem_G_iff, mem_G_iff]
    rw [← φ.injective.eq_iff, prodHEquiv_twist, Prod.mk.injEq]
  let e (g : (D.prod E).G) : D.G × E.G :=
    have hg := (hm g.val).mp g.property
    (⟨(φ g.val).1, hg.1⟩, ⟨(φ g.val).2, hg.2⟩)
  let f (z : D.G × E.G) : (D.prod E).G :=
    ⟨φ.symm (z.1.val, z.2.val), (hm _).mpr (by
      rw [φ.apply_symm_apply]
      exact ⟨z.1.property, z.2.property⟩)⟩
  have he : Continuous (fun g : (D.prod E).G => φ g.val) :=
    φ.continuous.comp continuous_subtype_val
  exact
    { toFun := e
      invFun := f
      left_inv := fun g => Subtype.ext (φ.symm_apply_apply g.val)
      right_inv := fun z => Prod.ext
        (Subtype.ext (congrArg Prod.fst (φ.apply_symm_apply (z.1.val, z.2.val))))
        (Subtype.ext (congrArg Prod.snd (φ.apply_symm_apply (z.1.val, z.2.val))))
      map_mul' := fun a b => Prod.ext
        (Subtype.ext (congrArg Prod.fst (map_mul φ a.val b.val)))
        (Subtype.ext (congrArg Prod.snd (map_mul φ a.val b.val)))
      continuous_toFun := ((continuous_fst.comp he).subtype_mk _).prodMk
        ((continuous_snd.comp he).subtype_mk _)
      continuous_invFun := (φ.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }

end UnramifiedUnitaryDatum
end Langlands.BaseChange.Unitary
