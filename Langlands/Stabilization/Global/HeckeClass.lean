import Langlands.Stabilization.Global.Hecke
import Langlands.Endoscopy.Data.Basic
import Langlands.Global.AdelicFiniteSetSplit
import Langlands.TraceFormula.TwistedDiscrete.Selection

/-! # Families of Frobenius classes and central character compatibility -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

/-- The unramified Weil quotient, written with the chosen Frobenius as positive generator. -/
abbrev UnramifiedWeil := Multiplicative ℤ

def frobenius : UnramifiedWeil := Multiplicative.ofAdd 1

/-- A semisimple matrix coordinate over Frobenius. -/
def FrobeniusLift (L : MatrixLGroup UnramifiedWeil) :=
  {x : ComplexGL L.n // (x, frobenius) ∈ L.group ∧
    Module.End.IsSemisimple (Matrix.toLin' x.val)}

/-- Only the dual group acts by change of coordinates. -/
def frobeniusConjugacy (L : MatrixLGroup UnramifiedWeil) : Setoid (FrobeniusLift L) where
  r x y := ∃ g : L.dual, g.val * x.val = y.val * g.val
  iseqv := by
    constructor
    · exact fun x => ⟨1, by simp⟩
    · rintro x y ⟨g, h⟩
      exact ⟨g⁻¹, by rw [Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h,
        mul_inv_cancel_right]⟩
    · rintro x y z ⟨g, h⟩ ⟨k, j⟩
      exact ⟨k * g, by rw [Subgroup.coe_mul, mul_assoc, h, ← mul_assoc, j, mul_assoc]⟩

abbrev FrobeniusClass (L : MatrixLGroup UnramifiedWeil) := Quotient (frobeniusConjugacy L)

/-- Equality of the twisted orbit with its central translate. The translate
uses the value at Frobenius of the central cocycle for the character. -/
def TwistCompatible (L : TwistedMatrixLGroup UnramifiedWeil)
    (a : center L.toMatrixLGroup) (c : FrobeniusClass L.toMatrixLGroup) : Prop :=
  ∃ x : FrobeniusLift L.toMatrixLGroup, Quotient.mk _ x = c ∧ ∃ g : L.dual,
    g.val * (L.twist * x.val * L.twist⁻¹) = (a.val * x.val) * g.val

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "P" => FinitePlace F
local notation:max "H[" v "]" => PlaceGroupPoints F G (Sum.inr v)

/-- The element with prescribed coordinate at one finite place and identity elsewhere. -/
def atOnePlace (v : P) (x : H[v]) : A :=
  finiteSetInsertion F G {Sum.inr v} fun i =>
    if h : i.val = Sum.inr v then h.symm ▸ x else 1

/-- The eigenvalues on characteristic functions of double cosets, with the
compact subgroup of volume one. The witness is the normalized spherical function. -/
def IsSphericalCharacter {J : Type} [Group J] (K : Subgroup J) (eig : J → ℂ) : Prop :=
  (∀ g, ∃ s : Finset J, IsDoubleCosetTransversal K g s) ∧
  ∃ φ : J → ℂ, φ 1 = 1 ∧ (∀ g, ∀ k ∈ K, ∀ l ∈ K, φ (k * g * l) = φ g) ∧
    ∀ g (s : Finset J), IsDoubleCosetTransversal K g s →
      ∀ y, (∑ x ∈ s, φ (y * x)) = eig g * φ y

/-- Local inputs for reading off a Satake character on characteristic functions
of double cosets. Only coordinates away from `bad` are used. -/
structure HeckeSpectrum where
  bad : Finset P
  K : ∀ v : P, OpenSubgroup H[v]
  compact : ∀ v : P, IsCompact (K v : Set H[v])
  L : P → TwistedMatrixLGroup UnramifiedWeil
  omega : ∀ v, center (L v).toMatrixLGroup
  eval : ∀ v, FrobeniusClass (L v).toMatrixLGroup → H[v] → ℂ
  normalized : ∀ v ∉ bad, ∀ c, eval v c 1 = 1
  biinvariant : ∀ v ∉ bad, ∀ c x, ∀ k ∈ K v, ∀ l ∈ K v, eval v c (k * x * l) = eval v c x
  character : ∀ v ∉ bad, ∀ c, IsSphericalCharacter (K v).toSubgroup (eval v c)
  separates : ∀ v ∉ bad, Function.Injective (eval v)

variable {F G}
namespace HeckeSpectrum

variable (U : HeckeSpectrum F G)

/-- A family at a fixed level. Infinite places are always excluded. -/
structure Family (S : Finset P) where
  good : U.bad ⊆ S
  value : ∀ v ∉ S, FrobeniusClass (U.L v).toMatrixLGroup

abbrev PartialFamily := Σ S, U.Family S

/-- The equivalence identifying restrictions and ignoring finitely many discrepancies. -/
def almostEqual : Setoid U.PartialFamily where
  r x y := ∀ᶠ v in cofinite, ∀ hx : v ∉ x.1, ∀ hy : v ∉ y.1, x.2.value v hx = y.2.value v hy
  iseqv := by
    constructor
    · exact fun _ => Eventually.of_forall fun _ _ _ => rfl
    · intro x y h
      exact h.mono fun _ e hy hx => (e hx hy).symm
    · intro x y z h k
      have out : ∀ᶠ v in cofinite, v ∉ y.1 := y.1.finite_toSet.compl_mem_cofinite
      filter_upwards [h, k, out] with v e d hy hx hz
      exact (e hx hy).trans (d hy hz)

abbrev HeckeClass := Quotient U.almostEqual

variable {U} {S T : Finset (FinitePlace F)}

def Family.restrict (c : U.Family S) (h : S ⊆ T) : U.Family T where
  good := c.good.trans h
  value v hv := c.value v (fun hs => hv (h hs))

def Family.toClass (c : U.Family S) : U.HeckeClass := Quotient.mk _ ⟨S, c⟩

/-- A central character on the adelic centre which descends to the rational
quotient, extends `χ`, and gives the unramified central scalar almost everywhere. -/
def Family.Compatible (c : U.Family S) (D : HeckeData F G) : Prop :=
  ∃ ζ : Subgroup.center A →ₜ* ℂˣ,
    (∀ z : Subgroup.center A, z.val ∈ rationalSubgroup F G → ζ z = 1) ∧
    (∀ z : D.X, ζ ⟨z.val, D.central z.property⟩ = D.χ z) ∧
    ∀ᶠ v in cofinite, ∀ hv : v ∉ S, ∀ z : Subgroup.center H[v],
      ∃ w : Subgroup.center A, w.val = atOnePlace F G v z.val ∧
        (ζ w).val = U.eval v (c.value v hv) z.val

/-- The triplet condition almost everywhere. -/
def Family.Twisted (c : U.Family S) : Prop :=
  ∀ᶠ v in cofinite, ∀ hv : v ∉ S, TwistCompatible (U.L v) (U.omega v) (c.value v hv)

/-- All compatible families at `S`, with no automorphy or twist test. -/
def CAAt (U : HeckeSpectrum F G) (D : HeckeData F G) (S : Finset P) : Set (U.Family S) :=
  {c | c.Compatible D}

/-- The enlarged class set used to receive transfers. -/
def CA (U : HeckeSpectrum F G) (D : HeckeData F G) : Set U.HeckeClass :=
  {a | ∃ S, ∃ c : U.Family S, c ∈ U.CAAt D S ∧ c.toClass = a}

end HeckeSpectrum
end Langlands.Stabilization.Global
