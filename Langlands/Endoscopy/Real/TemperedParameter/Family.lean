import Langlands.Endoscopy.Real.StandardClassical
import Langlands.Endoscopy.Real.UnitaryBaseChange

/-! # Bounded L-parameters of the quasi-split real classical groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Weil.Archimedean Parameter

/-- Quasi-split real `Sp_{2n}`, split `SO_{2n+1}`, `SO_{2n}^η` and `U_N` for `ℂ/ℝ`.
For `n > 0` the even group is `SO(n,n)` for `η = false` and `SO(n+1,n-1)` for
`η = true`. At `n = 0` both labels give the split trivial group. -/
inductive Classical where
  | sp (n : ℕ)
  | oddSO (n : ℕ)
  | evenSO (n : ℕ) (η : Bool)
  | unitary (N : ℕ)

/-- The discriminant `d` of the middle plane `⟨2, -2d⟩`: `1` (split) or `-1`. -/
def evenSign (η : Bool) : ℝˣ := if η then -1 else 1

/-- A square root of `evenSign η` in `ℂ`. -/
def evenRoot (η : Bool) : ℂ := if η then Complex.I else 1

theorem evenRoot_sq (η : Bool) : evenRoot η ^ 2 = algebraMap ℝ ℂ (evenSign η).val := by
  cases η <;> simp [evenRoot, evenSign, Complex.I_sq]

/-- `SO_{2(m+1)}^η` as a standard real classical datum. -/
def evenStandard (m : ℕ) (η : Bool) : StandardClassical :=
  .evenSO m (evenSign η) (evenRoot η) (evenRoot_sq η)

/-- Bounded L-parameters of a standard real classical group of positive rank: homomorphic
sections of `^L G → W_ℝ` whose standard image is continuous, semisimple and bounded. -/
structure StandardParameter (G : StandardClassical) where
  sectionMap : G.Section
  admissible : IsL (k := .archimedean) (W := RealWeil) (StandardClassical.image sectionMap)
  bounded : BoundedOnWeil (StandardClassical.image sectionMap)

namespace StandardParameter

variable {G : StandardClassical}

/-- The standard image as a tempered representation of `W_ℝ`. -/
def toGL (φ : StandardParameter G) : LRep .archimedean RealWeil G.degree :=
  ⟨StandardClassical.image φ.sectionMap, φ.admissible⟩

theorem tempered (φ : StandardParameter G) : TemperedL φ.toGL := φ.bounded

/-- Every discrete parameter is a bounded parameter. -/
def ofDiscrete (φ : StandardClassical.DiscreteParameter G) : StandardParameter G :=
  ⟨φ.sectionMap, φ.admissible, φ.bounded⟩

/-- Conjugacy by the full dual group, allowing the outer component in the even orthogonal
case (conjugacy by `O_{2n}(ℂ)`); in types B and C the outer action is trivial. -/
def Equiv (φ ψ : StandardParameter G) : Prop :=
  ∃ a : ℤˣ, StandardClassical.Related φ.sectionMap ψ.sectionMap a

/-- Conjugacy by the connected dual group alone. -/
def DualConj (φ ψ : StandardParameter G) : Prop :=
  StandardClassical.Related φ.sectionMap ψ.sectionMap 1

theorem dualOuter_comm (a b : ℤˣ) (x : G.Dual) :
    G.dualOuter a (G.dualOuter b x) = G.dualOuter b (G.dualOuter a x) := by
  rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, mul_comm]

theorem dualOuter_invol (a : ℤˣ) (x : G.Dual) : G.dualOuter a (G.dualOuter a x) = x := by
  rw [← MulAut.mul_apply, ← map_mul, Int.units_mul_self, map_one, MulAut.one_apply]

theorem weilAction_comm (a : ℤˣ) (w : RealWeil) (x : G.Dual) :
    G.dualOuter a (G.weilAction w x) = G.weilAction w (G.dualOuter a x) :=
  dualOuter_comm a (G.discriminant w) x

theorem related_refl (φ : G.Section) : StandardClassical.Related φ φ 1 :=
  ⟨1, fun w => by rw [map_one, MulAut.one_apply, one_mul, map_one, mul_one]⟩

theorem related_symm {φ ψ : G.Section} {a : ℤˣ} (h : StandardClassical.Related φ ψ a) :
    StandardClassical.Related ψ φ a := by
  obtain ⟨h, hh⟩ := h
  refine ⟨(G.dualOuter a h)⁻¹, fun w => ?_⟩
  have e := congrArg (G.dualOuter a) (hh w)
  rw [map_mul, map_mul, dualOuter_invol, weilAction_comm] at e
  rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]

theorem related_trans {φ ψ χ : G.Section} {a b : ℤˣ} (h₁ : StandardClassical.Related φ ψ a)
    (h₂ : StandardClassical.Related ψ χ b) : StandardClassical.Related φ χ (b * a) := by
  obtain ⟨h, hh⟩ := h₁
  obtain ⟨k, hk⟩ := h₂
  refine ⟨k * G.dualOuter b h, fun w => ?_⟩
  have e := congrArg (G.dualOuter b) (hh w)
  rw [map_mul, map_mul, weilAction_comm] at e
  rw [map_mul, MulAut.mul_apply, mul_assoc, e, ← mul_assoc, hk w, mul_assoc, ← map_mul]

theorem equiv_refl (φ : StandardParameter G) : Equiv φ φ := ⟨1, related_refl _⟩

theorem equiv_symm {φ ψ : StandardParameter G} (h : Equiv φ ψ) : Equiv ψ φ :=
  h.elim fun a ha => ⟨a, related_symm ha⟩

theorem equiv_trans {φ ψ χ : StandardParameter G} (h₁ : Equiv φ ψ) (h₂ : Equiv ψ χ) :
    Equiv φ χ :=
  h₁.elim fun a ha => h₂.elim fun b hb => ⟨b * a, related_trans ha hb⟩

instance setoid (G : StandardClassical) : Setoid (StandardParameter G) where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- In types B and C the equivalence is plain dual conjugacy. -/
theorem equiv_bc_iff {b : SplitBC.Family} {m : ℕ} (φ ψ : StandardParameter (.bc b m)) :
    Equiv φ ψ ↔ DualConj φ ψ := by
  refine ⟨fun ⟨a, h, hh⟩ => ⟨h, fun w => ?_⟩, fun h => ⟨1, h⟩⟩
  have e := hh w
  rw [show (StandardClassical.bc b m).dualOuter a = 1 from rfl, MulAut.one_apply] at e
  rw [map_one, MulAut.one_apply]
  exact e

/-- Equivalent parameters have conjugate standard images. -/
theorem image_conj {φ ψ : StandardParameter G} (h : Equiv φ ψ) :
    ∃ g : ComplexGL G.degree, ∀ w,
      g * StandardClassical.image φ.sectionMap w = StandardClassical.image ψ.sectionMap w * g := by
  obtain ⟨a, h, hh⟩ := h
  cases G with
  | bc b m =>
    let h' : SplitBC.dual b (m + 1) := h
    refine ⟨SplitBC.standard b (m + 1) h', fun w => ?_⟩
    let x : SplitBC.dual b (m + 1) := (φ.sectionMap.val w).left
    let y : SplitBC.dual b (m + 1) := (ψ.sectionMap.val w).left
    have e := hh w
    rw [show (StandardClassical.bc b m).dualOuter a = 1 from rfl, MulAut.one_apply,
      show (StandardClassical.bc b m).weilAction w = 1 from rfl, MulAut.one_apply] at e
    have e' : h' * x = y * h' := e
    change SplitBC.standard b (m + 1) h' * (SplitBC.standard b (m + 1) x * 1) =
      (SplitBC.standard b (m + 1) y * 1) * SplitBC.standard b (m + 1) h'
    rw [mul_one, mul_one, ← map_mul, ← map_mul, e']
  | evenSO m d r hr =>
    let E := EvenOrthogonal.component m (1 : ℂˣ)
    let h' : EvenOrthogonal.dual m := h
    refine ⟨orthogonalGL m (h'.val * E a), fun w => ?_⟩
    let x : EvenOrthogonal.dual m := (φ.sectionMap.val w).left
    let y : EvenOrthogonal.dual m := (ψ.sectionMap.val w).left
    let c := realDiscriminant d r hr w
    have pφ : (φ.sectionMap.val w).right = w := DFunLike.congr_fun φ.sectionMap.property w
    have pψ : (ψ.sectionMap.val w).right = w := DFunLike.congr_fun ψ.sectionMap.property w
    have e : (h' * MulAut.conjNormal (E a) x).val = (y * MulAut.conjNormal (E c) h').val :=
      congrArg Subtype.val (hh w)
    simp only [Subgroup.coe_mul, MulAut.conjNormal_apply] at e
    change orthogonalGL m (h'.val * E a) * orthogonalGL m (x.val *
        E (realDiscriminant d r hr (φ.sectionMap.val w).right)) =
      orthogonalGL m (y.val * E (realDiscriminant d r hr (ψ.sectionMap.val w).right)) *
        orthogonalGL m (h'.val * E a)
    rw [pφ, pψ, ← map_mul, ← map_mul]
    congr 1
    have hcomm : (E c)⁻¹ * (E a * E c) = E a := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm a, inv_mul_cancel_left]
    calc h'.val * E a * (x.val * E c)
        = (h'.val * (E a * x.val * (E a)⁻¹)) * (E a * E c) := by group
      _ = (y.val * (E c * h'.val * (E c)⁻¹)) * (E a * E c) := by rw [e]
      _ = y.val * E c * h'.val * ((E c)⁻¹ * (E a * E c)) := by group
      _ = y.val * E c * (h'.val * E a) := by rw [hcomm, mul_assoc]

end StandardParameter

/-- Bounded L-parameters of `U_N`: homomorphic sections of `^L U_N → W_ℝ` that are
continuous and bounded, with semisimple restriction to `W_ℂ`. -/
structure UnitaryParameter (N : ℕ) where
  param : Unitary.USection N
  cont : Continuous (fun w => (param.hom w).left)
  bounded : BoundedOnWeil (fun w => (param.hom w).left)
  semisimple : SemisimpleOnWeil (fun z : ComplexWeil => Unitary.restriction param z)

namespace UnitaryParameter

variable {N : ℕ}

/-- Conjugacy by the dual group `GL_N(ℂ)`. -/
def Equiv (φ ψ : UnitaryParameter N) : Prop :=
  ∃ g : ComplexGL N, ∀ w : RealWeil,
    SemidirectProduct.inl g * φ.param.hom w = ψ.param.hom w * SemidirectProduct.inl g

theorem equiv_refl (φ : UnitaryParameter N) : Equiv φ φ := ⟨1, fun w => by simp⟩

theorem equiv_symm {φ ψ : UnitaryParameter N} (h : Equiv φ ψ) : Equiv ψ φ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, fun w => ?_⟩
  rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hg w, mul_inv_cancel_right]

theorem equiv_trans {φ ψ χ : UnitaryParameter N} (h₁ : Equiv φ ψ) (h₂ : Equiv ψ χ) :
    Equiv φ χ := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨k, hk⟩ := h₂
  exact ⟨k * g, fun w => by rw [map_mul, mul_assoc, hg w, ← mul_assoc, hk w, mul_assoc]⟩

instance setoid (N : ℕ) : Setoid (UnitaryParameter N) where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

end UnitaryParameter

namespace Classical

/-- The standard datum of a symplectic or orthogonal group of positive rank. -/
def standard? : Classical → Option StandardClassical
  | .sp (m + 1) => some (.bc .sp m)
  | .oddSO (m + 1) => some (.bc .oddSO m)
  | .evenSO (m + 1) η => some (evenStandard m η)
  | _ => none

/-- Bounded parameters. The unique section for `sp 0`, `oddSO 0` and `evenSO 0 η`
is encoded by `PUnit`. The unitary case retains `UnitaryParameter N` even at zero. -/
def Parameter : Classical → Type
  | .sp (m + 1) => StandardParameter (.bc .sp m)
  | .oddSO (m + 1) => StandardParameter (.bc .oddSO m)
  | .evenSO (m + 1) η => StandardParameter (evenStandard m η)
  | .unitary N => UnitaryParameter N
  | _ => PUnit

instance setoid : (G : Classical) → Setoid G.Parameter
  | .sp (_ + 1) => StandardParameter.setoid _
  | .oddSO (_ + 1) => StandardParameter.setoid _
  | .evenSO (_ + 1) _ => StandardParameter.setoid _
  | .unitary N => UnitaryParameter.setoid N
  | .sp 0 | .oddSO 0 | .evenSO 0 _ => ⊤

/-- Bounded parameter classes with full orthogonal conjugacy for even SO
as in AGIKMS v3 §1.5, p. 20. -/
def ParameterClass (G : Classical) : Type := Quotient G.setoid

end Classical

end Langlands.Endoscopy.Real.TemperedParameter
