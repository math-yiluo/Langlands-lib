import Langlands.Endoscopy.GeometricTransfer.KHypercycle

/-! # Finite Weil chains for real torus complexes -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
open Langlands.Weil.Archimedean Principal SimultaneousTransfer Contraction
local notation "σ" => conjugation
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable {M N I : Type} [CommGroup M] [CommGroup N] {P : Arrow M N}
  {x : X M N} {y : Y M N}

/-- A coefficient at the Weil element `z j^e` in a finite one-chain. -/
structure Term (N : Type) [CommGroup N] where
  z : ℂˣ
  e : Bool
  coeff : ZForm N

namespace Term
variable (b : Term N) (C : Characters N)

def w : RealWeil := if b.e then ι b.z * ω else ι b.z

def diff : ZForm N := (if b.e then b.coeff.comp C.τ else b.coeff) / b.coeff

/-- Contribution from the two elements of the Galois group with section `1,j`. -/
def image : N →* ℂˣ := (zPower b.z⁻¹).comp b.coeff *
  (zPower ((if b.e then (-1 : ℂˣ) else 1)⁻¹ * (bar b.z)⁻¹)).comp (b.coeff.comp C.τ)

def value (c : RealWeil → ComplexDual N) : ℂˣ := (c b.w)⁻¹ b.coeff

def t : ZForm N := if b.e then b.coeff⁻¹ else 1

def v : N →* ℂˣ := (zPower b.z).comp b.coeff⁻¹

theorem diff_eq : b.diff C = b.t / b.t.comp C.τ := by
  apply MonoidHom.ext
  intro n
  cases h : b.e <;> simp [diff, t, h, div_eq_mul_inv, mul_comm]

theorem image_eq : b.image C = signPoint (b.t.comp C.τ) * (b.v * C.points σ b.v) := by
  apply MonoidHom.ext
  intro n
  rw [MonoidHom.mul_apply, MonoidHom.mul_apply, C.points_apply]
  cases h : b.e <;>
    simp only [image, t, v, h, Bool.false_eq_true, ite_true, ite_false, signPoint,
      MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.one_apply,
      zPower, MonoidHom.mk'_apply, toAdd_one,
      map_inv, map_zpow, inv_zpow, mul_zpow, inv_one, one_mul, zpow_zero]
  exact mul_left_comm _ _ _

variable [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]

theorem value_eq (hy : P.dual.IsCycle y) :
    b.value y.1 = y.1 ω b.t * contract (restrict hy) b.v := by
  rw [value, v, contract_power]
  cases h : b.e
  · simp only [w, t, h, Bool.false_eq_true, ite_false, map_one, one_mul, map_inv,
      MonoidHom.inv_apply]
    rfl
  · simp only [w, t, h, ite_true, hy.2.1]
    change (y.1 (ι b.z) * P.target.dualAction (ι b.z) (y.1 ω))⁻¹ b.coeff = _
    rw [Characters.dualAction_complex, MulAut.one_apply, MonoidHom.inv_apply,
      MonoidHom.mul_apply, mul_inv, map_inv, map_inv, mul_comm]
    rfl

end Term

/-- A degree-zero hypercycle given by a form and a finite list of terms,
allowing several contributions at the same Weil element. -/
structure WeilChain (P : Arrow M N) (I : Type) [Fintype I] where
  l : ZForm M
  terms : I → Term N
  anti : l.comp P.source.τ = l⁻¹
  differential : l.comp P.p = ∏ i, (terms i).diff P.target

namespace WeilChain
variable [Fintype I]

theorem diff_prod (b : I → Term N) (C : Characters N) :
    (∏ i, (b i).diff C) = (∏ i, (b i).t) / (∏ i, (b i).t).comp C.τ := by
  apply MonoidHom.ext
  intro n
  simp only [Term.diff_eq, MonoidHom.div_apply, MonoidHom.finsetProd_apply,
    MonoidHom.comp_apply, Finset.prod_div_distrib]

variable (B : P.WeilChain I)

def compress : P.Hypercycle :=
  ⟨B.l, ∏ i, (B.terms i).t, ∏ i, (B.terms i).v, B.anti, B.differential.trans (diff_prod _ _)⟩

def point : N →* ℂˣ := ∏ i, (B.terms i).image P.target

def Represents (x : X M N) : Prop :=
  ∃ a : M →* ℂˣ, (x * P.geometric.boundary a).1 σ = signPoint B.l ∧
    (x * P.geometric.boundary a).2 = B.point

def eval (y : Y M N) : ℂˣ := y.2 B.l * ∏ i, (B.terms i).value y.1

theorem point_eq : B.point = B.compress.point := by
  simp only [point, Term.image_eq, Finset.prod_mul_distrib, Hypercycle.point, compress,
    map_prod]
  congr 1
  apply MonoidHom.ext
  intro n
  simp only [signPoint, MonoidHom.comp_apply, MonoidHom.finsetProd_apply, map_prod]

theorem represents_iff : B.Represents x ↔ B.compress.Represents x := by
  rw [Represents, B.point_eq]
  rfl

theorem eval_eq [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]
    (hy : P.dual.IsCycle y) : B.eval y = B.compress.eval hy := by
  simp only [eval, Term.value_eq _ hy, Finset.prod_mul_distrib, Hypercycle.eval,
    compress, map_prod, mul_assoc]

end WeilChain

variable [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]

namespace Hypercycle
variable (H : P.Hypercycle)

def terms : Option (Index N) → Term N
  | none => ⟨1, true, H.t⁻¹⟩
  | some i => ⟨H.v (vector N i), false, (coord N i)⁻¹⟩

theorem prod_t : (∏ i, (H.terms i).t) = H.t := by
  rw [Fintype.prod_option]
  simp [terms, Term.t]

theorem prod_v : (∏ i, (H.terms i).v) = H.v := by
  rw [Fintype.prod_option]
  have h : (H.terms none).v = 1 := by
    apply MonoidHom.ext
    intro n
    simp [terms, Term.v, zPower]
  erw [h, one_mul]
  simp only [Term.v, terms, inv_inv]
  exact expand H.v

def expandChain : P.WeilChain (Option (Index N)) where
  l := H.l
  terms := H.terms
  anti := H.anti
  differential := by rw [WeilChain.diff_prod, H.prod_t, H.compatibility]

theorem compress_expand : H.expandChain.compress = H := by
  simp only [WeilChain.compress, expandChain, H.prod_t, H.prod_v]

end Hypercycle

theorem exists_weilChain [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
    (hx : P.geometric.IsCycle x) :
    ∃ B : P.WeilChain (Option (Index N)), B.Represents x ∧
      ∀ {y : Y M N}, P.dual.IsCycle y → P.pairing.pair x y = B.eval y := by
  obtain ⟨H, hH, e⟩ := exists_hypercycle hx
  refine ⟨H.expandChain, ?_, fun hy => ?_⟩
  · rwa [WeilChain.represents_iff, Hypercycle.compress_expand]
  · rw [WeilChain.eval_eq _ hy, Hypercycle.compress_expand, e hy]

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
