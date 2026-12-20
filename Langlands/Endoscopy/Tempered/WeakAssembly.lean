import Langlands.Endoscopy.Tempered.WeakFamily
import Langlands.Endoscopy.Tempered.WeakPacket

/-! # Assembling the weak comparison parameter from simple blocks -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

open Parameter Parameter.GlobalGL Parameter.LocalKind Real.RestrictedTrace

universe i u w

/-- Irreducibility on the whole local source, retaining the Deligne action. -/
def IrreducibleLocal {W : Type w} [Group W] [TopologicalSpace W] {n : ℕ}
    (r : LRep nonarchimedean W n) : Prop :=
  ∀ U : Submodule ℂ (Fin n → ℂ),
    (∀ g, ∀ x ∈ U, (r.val g).val.mulVec x ∈ U) → U = ⊥ ∨ U = ⊤

/-- A multiset with a prescribed number of each index. -/
def assemble {I : Type i} [Fintype I] {B : Type u} (b : I → B) (m : I → ℕ) : Multiset B :=
  (Finset.univ : Finset I).val.bind fun a => Multiset.replicate (m a) (b a)

/-- Standard images at the distinguished place of a simple ambient datum.
`gl` and `rem` specify the chosen discrete Levi. `true` denotes negative sign. -/
structure LocalData (I : Type i) [Fintype I] (W : Type w) [Group W] [TopologicalSpace W] where
  series : Series
  N : ℕ
  target : Bool
  conj : ConjugationData W
  ordinary : series = .arthur → conj = .untwisted W
  rank : I → ℕ+
  mult : I → ℕ
  positive : ∀ a, 0 < mult a
  repeated : ∃ a, 1 < mult a
  smaller : ∀ a, (rank a : ℕ) < N
  total : ∑ a, mult a * (rank a : ℕ) = N
  gl : I → ℕ
  rem : I → ℕ
  split : ∀ a, mult a = 2 * gl a + rem a
  discrete : ∀ a, rem a ≤ 1
  sign : I → Bool
  parity : ∀ a, sign a ≠ target → Even (mult a)
  rep : ∀ a, LRep nonarchimedean W (rank a)
  simple : ∀ a, IrreducibleLocal (rep a)
  bounded : ∀ a, TemperedL (rep a)
  form : ∀ a, HasParity (onL nonarchimedean conj) (rep a).val (if sign a then -1 else 1)
  distinct : Function.Injective (fun a =>
    (⟨rank a, lClassOf (rep a), 1⟩ : Block (LocalLabel nonarchimedean W)))

variable {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]

namespace LocalData
variable (D : LocalData I W)

def signs : Signs I where
  dim a := D.rank a
  mult := D.mult
  good a := D.sign a = D.target
  special := match D.series with
    | .arthur => !D.target
    | .mok => false

def block (a : I) : Block (LocalLabel nonarchimedean W) :=
  ⟨D.rank a, lClassOf (D.rep a), 1⟩

/-- Global classes with an assigned type and the prescribed local image.
These fields make sense before choosing any lift of the sum. -/
structure Simple (C : CuspidalData.{u}) where
  mu : ∀ a, C.Class (D.rank a)
  fixed : ∀ a, C.dual (D.rank a) (mu a) = mu a
  typeOf : ∀ n, C.Class n → Bool
  correct : ∀ a, typeOf (D.rank a) (mu a) = D.sign a
  component : Components C nonarchimedean W
  atU : ∀ a, component (D.rank a) (mu a) = lClassOf (D.rep a)

namespace Simple
variable {D} {C : CuspidalData.{u}} (A : D.Simple C)

def entry (a : I) : Block C.Class := ⟨D.rank a, A.mu a, 1⟩

def param := assemble A.entry D.mult

def glPart := assemble A.entry D.gl

def residual := assemble A.entry D.rem

/-- Conditions on the standard image, including the opposite-parity rule
and the residual factor of the Levi. -/
structure Assembled : Prop where
  injective : Function.Injective A.entry
  degree_eq : degree A.param = D.N
  generic : Generic A.param
  fixed : SelfDual C A.param
  mult : ∀ a, A.param.count (A.entry a) = D.mult a
  opposite : ∀ b ∈ A.param, A.typeOf b.m b.label ≠ D.target → Even (A.param.count b)
  gl_mult : ∀ a, A.glPart.count (A.entry a) = D.mult a / 2
  rem_mult : ∀ a, A.residual.count (A.entry a) = D.mult a % 2
  correct : ∀ b ∈ A.residual, A.typeOf b.m b.label = D.target
  elliptic : Elliptic C A.residual
  induced : A.param = A.glPart + dual C A.glPart + A.residual
  full_at_u : localize A.component A.param = assemble D.block D.mult
  gl_at_u : localize A.component A.glPart = assemble D.block D.gl
  residual_at_u : localize A.component A.residual = assemble D.block D.rem
  support : ∀ b, b ∈ A.param ↔ ∃ a, A.entry a = b
  generated : ∀ s, Generated (C := C) A.param s ↔ ∃ m : I → ℕ, assemble A.entry m = s
  family_at_u : ∀ m : I → ℕ, localize A.component (assemble A.entry m) = assemble D.block m

end Simple
end LocalData

/-- The constructed generic parameter, its Levi and its entire generated family. -/
def WeakAssemblyStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
    (D : LocalData I W) {C : CuspidalData.{u}} (A : D.Simple C), A.Assembled

end Langlands.Endoscopy.Tempered.WeakGlobalization
