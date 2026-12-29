import Langlands.Stabilization.Global.DihedralComparison
import Langlands.Endoscopy.EllipticSL2.RealStability

/-! # The two projections of a dihedral class at a real place -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical MatrixGroups
open Langlands.Global Langlands.Endoscopy.EllipticSL2 MeasureTheory
open Langlands.Endoscopy.EllipticSL2.RealSheets

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe k z
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

namespace Dihedral.PacketTest

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)

/-- The same actions and signs on a new product, changing one test. -/
def replaceAt (v : R.places) (q : X.D.localTests R.σ v.val) (u : X.Level S)
    (hu : u.val = R.product.tensor (Function.update R.test v q)) : PacketTest.{k,z} X S u where
  places := R.places
  infinity := R.infinity
  finite := R.finite
  σ := R.σ
  product := R.product
  level := R.level
  test := Function.update R.test v q
  decomposes := hu
  volume := R.volume
  label := R.label
  rep := R.rep
  irreducible := R.irreducible
  sign := R.sign
  square := R.square

/-- The action of the replacement test is conjugate to that of the
original test with the labels permuted and their signs reversed. -/
def ExchangesSigns (v : R.places) (q : X.D.localTests R.σ v.val) : Prop :=
  ∃ τ : Equiv.Perm (R.label v), ∀ b, R.sign v (τ b) = - R.sign v b ∧
    ∃ E : (R.rep v (τ b)).V ≃L[ℂ] (R.rep v b).V,
      (R.rep v b).act q = (E.toContinuousLinearMap.comp
        ((R.rep v (τ b)).act (R.test v))).comp E.symm.toContinuousLinearMap

/-- Local realization and factorization of the two orbital maps with
all other factors of the product held fixed. -/
def RealFactor {D : Type} (B : HeckeSystem X D) (e : D) (v : R.places)
    [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
    (dg : Measure (SL(2, ℝ))) [dg.IsHaarMeasure] {d : ℝ} [Fact (¬ IsSquare d)]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))
    [dt.IsHaarMeasure] (a t : ℝˣ)
    (J : X.D.localTests R.σ v.val →ₗ[ℂ] groupTests) : Prop :=
  (∃ w : InfinitePlace F, w.IsReal ∧ v.val = Sum.inl w) ∧
  (∃ α : PlaceGroupPoints F X.G v.val ≃ₜ* SL(2, ℝ), ∀ p x, (J p).val (α x) = p.val x) ∧
  (∀ p (u : X.Level S), u.val = R.product.tensor (Function.update R.test v p) →
    SameRealRegularIntegrals dg (J (R.test v)) (J p) →
      X.stable (includeLevel f) = X.stable (includeLevel u)) ∧
  ∃ L : torusTests d →ₗ[ℂ] ((B.Y e).Regular → ℂ), ∀ p (u : X.Level S),
    u.val = R.product.tensor (Function.update R.test v p) →
      (B.M e).orbital (includeLevel u) = L (realTransfer a dg dt t (J p))

end Dihedral.PacketTest

open Dihedral in
/-- Separate the stable and endoscopic contributions by reflection in one
real factor. Compare both with the type (a) weights on the two products. -/
def DihedralReflectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {D : Type}
    {B : HeckeSystem X D} {e : D} {c : Dihedral.Class X} (P : Pair B e c)
    (I A : X.U.ClassParts X.D) (T : B.Classes), B.Admissible →
    B.ClassIdentity id (I - A) T → X.Stable A → (B.Y e).Stable (T e) →
    ∀ {S : Finset (FinitePlace F)}, X.V ⊆ S → P.SoleFibre T S →
    ∀ {f : X.Level S} (R : PacketTest.{k,z} X S f) (v : R.places)
      [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
      (dg : Measure (SL(2, ℝ))) [dg.IsHaarMeasure] {d : ℝ} [Fact (¬ IsSquare d)]
      [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))
      [dt.IsHaarMeasure] (a t : ℝˣ)
      (J : X.D.localTests R.σ v.val →ₗ[ℂ] groupTests), R.RealFactor B e v dg dt a t J →
    ∀ q, J q = realReflection (J (R.test v)) →
    ∃ (u : X.Level S) (hu : u.val = R.product.tensor (Function.update R.test v q))
      (g g' : B.Tests), (∀ i, (B.M i).Matches (includeLevel f) (g i)) ∧
      (∀ i, (B.M i).Matches (includeLevel u) (g' i)) ∧
      A (includeLevel u) = A (includeLevel f) ∧ T e (g' e) = - T e (g e) ∧
      let x := I (includeLevel f) c
      let x' := I (includeLevel u) c
      let y := A (includeLevel f) c
      let s := T e (g e) P.first + T e (g e) P.second
      let R' := R.replaceAt v q u hu
      B.iota e = 1 / 4 ∧ y = (x + x') / 2 ∧ s = 2 * (x - x') ∧
      (R.ExchangesSigns v q → R'.unsigned = R.unsigned ∧ R'.signed = - R.signed ∧
        ((x = R.discrete ∧ x' = R'.discrete) ↔ (y = R.unsigned / 2 ∧ s = 2 * R.signed)))

end Langlands.Stabilization.Global
