import Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus
import Langlands.Endoscopy.SimultaneousTransfer.CharacterRows
import Mathlib.Algebra.Group.Shrink

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme LocalDuality
open scoped PointInstances

universe u w v
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)

/-- A strongly regular row matching the specified source point. -/
structure RowAt (p : Regular Z.X.α) where
  index : Z.RowIndex
  mem : p.val ∈ Z.fiber index

namespace RowAt
variable {Z} {p : Regular Z.X.α} (r b : Z.RowAt p)

/-- Matching a single source point determines the entire fiber. -/
theorem same : Z.fiber r.index = Z.fiber b.index := by
  exact (NormData.locus_eq_geometric _ _ r.index.2 r.mem).trans
    (NormData.locus_eq_geometric _ _ b.index.2 b.mem).symm

/-- Evaluate the matching pair on this row. -/
def pair (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber r.index) :
    (Z.main r.index.1).N.Pairs (Z.Y (Z.top r.index.1)).E := ⟨(r.index.2.val, q.val), hq⟩

/-- Relative root term, with second argument fixed at the source point. -/
def roots (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber r.index) : ℂˣ :=
  let f := (Z.main r.index.1).A.relative.roots
  (f (r.pair q hq)).deltaII * (f (r.pair p r.mem)).deltaII⁻¹

/-- Pairing term before inversion in the transfer factor. -/
def cycle (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber r.index) : PairingTerm F :=
  (Z.main r.index.1).A.relative.cycles (r.pair q hq) (r.pair p r.mem)

/-- Conditions on the two contributions to the bifactor for a single point. -/
def Shift (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber b.index) (v : ℂˣ) : Prop :=
  let h := (r.same b).symm ▸ hq
  r.roots q h = b.roots q hq ∧ (r.cycle q h).deltaImp = v * (b.cycle q hq).deltaImp

theorem shift_one (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber b.index) :
    b.Shift b q hq 1 := ⟨rfl, (one_mul _).symm⟩

theorem Shift.trans {s : Z.RowAt p} {q : Regular Z.X.α} {hb : q.val ∈ Z.fiber b.index}
    {hr : q.val ∈ Z.fiber r.index} {x y : ℂˣ} (h : s.Shift r q hr x) (h' : r.Shift b q hb y) :
    s.Shift b q hb (x * y) :=
  ⟨h.1.trans h'.1, h.2.trans (by rw [h'.2, mul_assoc])⟩

omit [CharZero F] in
private theorem ratio (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber r.index) :
    Z.factor r.index q * (Z.factor r.index p)⁻¹ =
      ((r.roots q hq * (r.cycle q hq).deltaImp : ℂˣ) : ℂ) := by
  have h := (Z.main r.index.1).A.ratio (r.pair q hq) (r.pair p r.mem)
  unfold factor NormData.extend
  rw [dite_eq_left hq, dite_eq_left r.mem]
  rw [← Units.val_inv_eq_inv_val, ← Units.val_mul]
  exact congrArg (fun u : ℂˣ => (u : ℂ)) h

omit [CharZero F] in
private theorem anchor_ne : Z.factor r.index p ≠ 0 := by
  unfold factor NormData.extend
  rw [dite_eq_left r.mem]
  exact Units.ne_zero _

variable {r b}

theorem Shift.ratio_eq {q : Regular Z.X.α} {hq : q.val ∈ Z.fiber b.index} {v : ℂˣ}
    (h : r.Shift b q hq v) :
    Z.factor r.index q * (Z.factor r.index p)⁻¹ =
      v.val * (Z.factor b.index q * (Z.factor b.index p)⁻¹) := by
  rw [r.ratio q ((r.same b).symm ▸ hq), b.ratio q hq, h.1, h.2]
  simp only [Units.val_mul]
  ac_rfl

private theorem cross (x y a : ℂ) (ha : a ≠ 0) :
    x⁻¹ * y = (x * a⁻¹)⁻¹ * (y * a⁻¹) := by
  rw [mul_inv, inv_inv, mul_mul_mul_comm, mul_inv_cancel₀ ha, mul_one]

theorem Shift.compare {i k : Regular Z.X.α} {hi : i.val ∈ Z.fiber b.index}
    {hk : k.val ∈ Z.fiber b.index} {x y : ℂˣ} (h : r.Shift b i hi x) (h' : r.Shift b k hk y) :
    (Z.factor r.index i)⁻¹ * Z.factor r.index k =
      (y.val / x.val) * ((Z.factor b.index i)⁻¹ * Z.factor b.index k) := by
  rw [cross _ _ _ r.anchor_ne, cross (Z.factor b.index i) (Z.factor b.index k) _ b.anchor_ne,
    h.ratio_eq, h'.ratio_eq,
    mul_inv, div_eq_mul_inv, mul_mul_mul_comm, mul_comm x.val⁻¹]

end RowAt

local notation "K" => AlgebraicClosure F
local notation "model" => Z.X.D.model

/-- Vary the bifactor at one anchor by individual characters of the full centralizer. -/
def FullVariation (p : Regular Z.X.α) : Prop :=
  ∃ b : Z.RowAt p, ∀ ψ : TorusH1 F K (model p).full →* ℂˣ, ∃ r : Z.RowAt p,
    ∀ (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber b.index) (a : (model p).ClassKernel),
      (model p).RepresentsClass q.val a → r.Shift b q hq (ψ a.val)

/-- Vary the bifactor by individual fixed points of the dual torus, with the
value specified by the local Tate cup product. -/
def TateVariation (p : Regular Z.X.α) : Prop :=
  ∃ b : Z.RowAt p, ∀ κ : fixedDual (torusAction F K (model p).full), ∃ r : Z.RowAt p,
    ∀ (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber b.index) (a : (model p).ClassKernel),
      (model p).RepresentsClass q.val a → ∀ v, HasTorusValue F K (model p).full κ a.val v →
        r.Shift b q hq v

variable {Z} {p : Regular Z.X.α}

theorem fullVariation_of_subsingleton (b : Z.RowAt p) [Subsingleton (model p).ClassKernel] :
    Z.FullVariation p := by
  let m := model p
  let c := m.subgroupEquiv Z.X.D.reductive (m.throughTorus Z.X.D.reductive Z.X.D.finiteOrder)
  refine ⟨b, fun ψ => ⟨b, fun q hq a _ => ?_⟩⟩
  have ha : c a = 1 := by
    rw [Subsingleton.elim a (c.symm 1), Equiv.apply_symm_apply]
  have he : ψ a.val = 1 := (congrArg (fun z => ψ z.val) ha).trans (map_one ψ)
  rw [he]
  exact b.shift_one q hq

theorem TateVariation.full (h : Z.TateVariation p) (ht : IsTorus (model p).Z) :
    Z.FullVariation p := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun ψ => ?_⟩
  obtain ⟨e, he⟩ := (torusDuality F K (model p).full ht).1.2.2.2.exists
  obtain ⟨c, hc⟩ := e.surjective ψ
  obtain ⟨κ, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨r, hr⟩ := hb κ
  refine ⟨r, fun q hq a ha => hr q hq a ha _ ((he κ _ _).mp ?_)⟩
  rw [← hc]
  rfl

private def liftChar {C : Type v} [CommGroup C] {A : Type w} [AddCommGroup A]
    (e : Additive C ≃+ A) (χ : AddChar A ℂ) : C →* ℂˣ where
  toFun x := (χ.val_isUnit (e (Additive.ofMul x))).unit
  map_one' := by
    apply Units.ext
    change χ (e 0) = 1
    rw [map_zero, AddChar.map_zero_eq_one]
  map_mul' x y := by
    apply Units.ext
    change χ (e (Additive.ofMul x + Additive.ofMul y)) = χ _ * χ _
    rw [map_add, AddChar.map_add_eq_mul]

private theorem shrink_group (C : Type v) [CommGroup C] [Finite C] :
    ∃ (A : Type w) (_ : AddCommGroup A) (_ : Fintype A), Nonempty (Additive C ≃+ A) := by
  let := Fintype.ofFinite (Additive C)
  let A := ULift.{w} (Fin (Fintype.card (Additive C)))
  let e : A ≃ Additive C := Equiv.ulift.trans (Fintype.equivFin _).symm
  have : Small.{w} (Additive C) := ⟨A, ⟨e.symm⟩⟩
  exact ⟨Shrink.{w} (Additive C), inferInstance, Fintype.ofEquiv _ (equivShrink _),
    ⟨Shrink.addEquiv.symm⟩⟩

/-- The row shifts supply the character table on the actual rational classes.
The group of columns can be placed in the universe of the endoscopic indices. -/
theorem FullVariation.characters (h : Z.FullVariation p) :
    ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0) := by
  classical
  let m := model p
  have ht := m.throughTorus Z.X.D.reductive Z.X.D.finiteOrder
  let S := m.classSubgroup Z.X.D.reductive ht
  let c := m.subgroupEquiv Z.X.D.reductive ht
  have := m.finite_full
  obtain ⟨A, gA, fA, ⟨e⟩⟩ := shrink_group.{w, u} ↥S
  obtain ⟨b, hb⟩ := h
  have shift (χ : AddChar A ℂ) : ∃ r : Z.RowAt p, ∀ (q : Regular Z.X.α)
      (hq : q.val ∈ Z.fiber b.index) (a : m.ClassKernel), m.RepresentsClass q.val a →
        r.Shift b q hq (liftChar e χ (c a)) := by
    obtain ⟨ψ, hψ⟩ := m.extend_character Z.X.D.reductive ht (liftChar e χ)
    obtain ⟨r, hr⟩ := hb ψ
    refine ⟨r, fun q hq a ha => ?_⟩
    rw [← hψ]
    exact hr q hq a ha
  choose r hr using shift
  let R := Z.representatives (r 0).index
  let d := R.classEquiv m (r 0).mem
  let col := d.trans (c.trans ((Additive.ofMul : ↥S ≃ Additive ↥S).trans e.toEquiv))
  have compare (χ : AddChar A ℂ) (i k : ↥R.reps) :
      (Z.factor (r χ).index i.val)⁻¹ * Z.factor (r χ).index k.val =
        χ (col k - col i) * ((Z.factor b.index i.val)⁻¹ * Z.factor b.index k.val) := by
    have hs (j : ↥R.reps) := hr χ j.val
      (show j.val.val ∈ Z.fiber b.index from (r 0).same b ▸ R.classes.mem j)
      (d j) (R.classEquiv_spec m (r 0).mem j)
    rw [AddChar.map_sub_eq_div]
    exact (hs i).compare (hs k)
  refine ⟨⟨A, fun χ => (r χ).index, fun χ => (r χ).same (r 0), col, ?_⟩, (r 0).mem⟩
  intro χ i k
  rw [compare χ i k, compare 0 i k, AddChar.zero_apply, one_mul]

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
