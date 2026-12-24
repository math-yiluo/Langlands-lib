import Langlands.Stabilization.Global.HeckeOutsideHaar
import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-! # From pure tensors to the basis used in character products -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global

universe z t

variable {A : Type} [Group A] [TopologicalSpace A] {M : HaarData A}
  {Q : Submodule ℂ (A → ℂ)} {S : Type} [Fintype S] {H : S → Type} [∀ v, Group (H v)]
  [∀ v, TopologicalSpace (H v)] {N : ∀ v, HaarData (H v)}
  {D : ∀ v, Submodule ℂ (H v → ℂ)}

/-- A multilinear realization of the displayed factors in the outside
fixed vectors, equivariant for insertion at the displayed places. -/
structure TestAction.PureTensors (R : TestAction.{z} M Q)
    (P : ∀ v, TestAction.{t} (N v) (D v)) (U : Set A) (i : (∀ v, H v) → A) where
  vec : ContinuousMultilinearMap ℂ (fun v => (P v).V) R.V
  fixed : ∀ a, R.Fixed U (vec a)
  total : ∀ x, R.Fixed U x → x ∈ (Submodule.span ℂ (Set.range vec)).topologicalClosure
  pairing : ∀ a b, Inner.inner ℂ (vec a) (vec b) = ∏ v, Inner.inner ℂ (a v) (b v)
  action : ∀ h a, R.π (i h) (vec a) = vec (fun v => (P v).π (h v) (a v))

/-- Compare the volume of one cylinder with the corresponding product
volume, using the scalar on the pullback of a product of local tests. -/
def HaarData.Calibrated (M : HaarData A) (N : ∀ v, HaarData (H v)) (u : A → ℂ)
    (p : A → ∀ v, H v) (b : ℂ) : Prop :=
  letI := M.measurable
  letI : ∀ v, MeasurableSpace (H v) := fun v => (N v).measurable
  let ν := Measure.pi fun v => (N v).vol
  ∃ T, MeasurableSet T ∧ 0 < ν.real T ∧
    b * ((M.vol.restrict (Function.support u)).real (p ⁻¹' T) : ℂ) = ν.real T

/-- A product basis with the prescribed normalization exists for the
trivial central subgroup once the fixed space is realized by pure tensors
and one volume has been compared. -/
def HeckePureTensorsStatement : Prop :=
  HeckeOutsideHaarStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}
    (B : D.ProductAt τ S), D.X = ⊥ →
  ∀ {M : HaarData (AdelicGroupPoints F G)} {Q : Submodule ℂ (AdelicGroupPoints F G → ℂ)}
    (R : TestAction.{z} M Q) {H : S → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
    [∀ v, IsTopologicalGroup (H v)] [∀ v, T2Space (H v)] [∀ v, LocallyCompactSpace (H v)]
    [∀ v, SecondCountableTopology (H v)] {N : ∀ v, HaarData (H v)}
    {L : ∀ v, Submodule ℂ (H v → ℂ)} (P : ∀ v, TestAction.{t} (N v) (L v))
    (e : (∀ v : S, PlaceGroupPoints F G v.val) ≃ₜ* (∀ v, H v)) (b : ℂ),
    let u := D.outsideValue B.K (finitePlacesIn S)
    let p := fun x => e (finiteSetProjection F G S x)
    let i := fun h => finiteSetInsertion F G S (e.symm h)
    R.PureTensors P B.outsideUnits i → M.Calibrated N u p b →
    ∃ C : R.ProductBasis P B.outsideUnits u p, b * (C.c : ℂ) = 1

end Langlands.Stabilization.Global
