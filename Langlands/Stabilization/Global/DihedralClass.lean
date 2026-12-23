import Langlands.Stabilization.Global.HeckeFamilyProduct
import Langlands.Stabilization.Global.HeckeSystem
import Langlands.Stabilization.Coefficient.SL2Coefficient
import Langlands.GroupScheme.SpecialLinear
import Langlands.GroupScheme.Torus.WeilRestrictionNormOne

/-! # The type (a) dihedral class of split SL₂ -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean

namespace Langlands.Stabilization.Global
open Coefficient HeckeSpectrum

universe i k z
variable {F : Type} [Field F] [NumberField F]

namespace Dihedral

abbrev Class (X : HeckeStage F) := ↥(X.U.CA X.D)

/-- The spherical character on an adelic torus outside finitely many places. -/
def Represents (Y : HeckeStage F) (θ : AdelicGroupPoints F Y.G →ₜ* ℂˣ)
    (a : Class Y) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (x : Y.U.Family S), x.toClass = a.val ∧
    ∀ᶠ v in cofinite, ∀ hv : v ∉ S, ∀ t,
      Y.U.eval v (x.value v hv) t = (θ (atOnePlace F Y.G v t)).val

variable {X : HeckeStage F} {D : Type i} (B : HeckeSystem X D)

/-- A regular pair of inverse automorphic characters on one norm-one torus
whose classes transfer to the same class of split SL₂. -/
structure Pair (e : D) (c : Class X) where
  split : X.G = Langlands.GroupScheme.SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
  ordinary : ∀ x, X.D.θ x = x
  E : IntermediateField F (AlgebraicClosure F)
  quadratic : Module.finrank F E = 2
  torus :
    letI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
    (B.Y e).G =
    (Langlands.GroupScheme.WeilGm.normOneCommGroupScheme (CommRingCat.of F) E).toGrp
  datum : GlobalData F (slTwoDatum E quadratic)
  coordinates : SL2Coordinates E quadratic datum
  coefficient : B.iota e = (arthurCoefficient datum : ℂ)
  θ : AdelicGroupPoints F (B.Y e).G →ₜ* ℂˣ
  rational : ∀ x ∈ rationalSubgroup F (B.Y e).G, θ x = 1
  unitary : ∀ x, ‖(θ x).val‖ = 1
  regular : ∃ x, θ x ≠ (θ x)⁻¹
  first : Class (B.Y e)
  second : Class (B.Y e)
  distinct : first ≠ second
  direct : Represents (B.Y e) θ first
  inverse : Represents (B.Y e) θ⁻¹ second
  image : (B.M e).T.Related first c
  image_inv : (B.M e).T.Related second c

variable {B} {e : D} {c : Class X}

/-- Exclude any other contributing torus class over `c` at the given
test. Either or both of the two indicated values may be zero. -/
def Pair.Only (P : Pair B e c) (T : B.Classes) (S : Finset (FinitePlace F))
    (g : B.Tests) : Prop :=
  e ∈ B.active S ∧
  (∀ a ∈ (T e (g e)).support, (B.M e).T.Related a c → a = P.first ∨ a = P.second) ∧
  ∀ d ∈ B.active S, d ≠ e → ∀ a ∈ (T d (g d)).support, ¬(B.M d).T.Related a c

/-- Finite local lists for evaluating the two sides of the multiplicity
formula on a product, keeping just the spherical member outside `places`. -/
structure PacketTest (X : HeckeStage F) (S : Finset (FinitePlace F)) (f : X.Level S) where
  places : Finset (Place F)
  infinity : ∀ v, Sum.inl v ∈ places
  finite : finitePlacesIn places = S
  σ : HeckeData.Symmetries F X.G
  product : X.D.ProductAt σ places
  level : product.K = X.U.K
  test : ∀ v : places, X.D.localTests σ v.val
  decomposes : f.val = product.tensor test
  volume : ∀ v : places, HaarData (PlaceGroupPoints F X.G v.val)
  label : places → Type k
  [fintype : ∀ v, Fintype (label v)]
  rep : ∀ v, label v → TestAction.{z} (volume v) (X.D.localTests σ v.val)
  irreducible : ∀ v a, IsTopologicallyIrreducible (rep v a).π
  sign : ∀ v, label v → ℂ
  square : ∀ v a, sign v a ^ 2 = 1

attribute [instance] PacketTest.fintype

namespace PacketTest
variable {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)

def trace (v : R.places) (a : R.label v) := operatorTrace ((R.rep v a).act (R.test v))

def unsigned : ℂ := ∏ v, ∑ a, R.trace v a

def signed : ℂ := ∏ v, ∑ a, R.sign v a * R.trace v a

def multiplicity (a : ∀ v, R.label v) : ℕ := if ∏ v, R.sign v (a v) = 1 then 1 else 0

def discrete : ℂ := ∑ a : ∀ v, R.label v, (R.multiplicity a : ℂ) * ∏ v, R.trace v (a v)

end PacketTest
end Dihedral

open Dihedral in
/-- Comparison of (3.3.10) with the type (a) multiplicities, retaining
the errors of the stable and transferred character evaluations. -/
def DihedralClassStatement : Prop :=
  SL2CoefficientStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {D : Type i}
    {B : HeckeSystem X D} {e : D} {c : Class X} (P : Pair B e c)
    (I A : X.U.ClassParts X.D) (T : B.Classes),
    B.ClassIdentity id (I - A) T →
    ∀ {S : Finset (FinitePlace F)}, X.V ⊆ S → ∀ (f : X.Level S) (g : B.Tests),
      B.Matching S f g → P.Only T S g → ∀ R : PacketTest.{k,z} X S f,
      let x := I (includeLevel f) c
      let y := A (includeLevel f) c
      let a := T e (g e) P.first
      let b := T e (g e) P.second
      B.iota e = 1 / 4 ∧ x - y = (a + b) / 4 ∧
      (∀ l, (R.multiplicity l : ℂ) = (1 + ∏ v, R.sign v (l v)) / 2) ∧
      R.discrete = (R.unsigned + R.signed) / 2 ∧
      x - R.discrete = (y - R.unsigned / 2) + ((a - R.signed) + (b - R.signed)) / 4 ∧
      (a + b = 2 * R.signed → (x = R.discrete ↔ y = R.unsigned / 2))

end Langlands.Stabilization.Global
