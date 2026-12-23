import Langlands.Endoscopy.Weighted.FacetHyperspecialDescent
import Langlands.Endoscopy.Weighted.FacetHyperspecialSplit
import Langlands.Endoscopy.Weighted.FacetHyperspecialLattice
import Langlands.Endoscopy.Weighted.FacetHyperspecialRootLines
import Langlands.Endoscopy.Weighted.FacetHyperspecialSimpleLift
import Langlands.Endoscopy.Weighted.FacetHyperspecialToral
import Langlands.Endoscopy.Weighted.FacetHyperspecial

/-! # The chart lattice of a primitive test pinning at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie

universe i x y r u g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] affineBaseChange
attribute [local instance] splitNormedField splitUltrametric splitComplete splitHasExtension
  splitIntegerAlgebra splitScalarTower splitHenselian splitResidue

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "O" => extensionIntegers F (SeparableClosure F)
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

/-- **Coordinate description of the geometric lattice.** Let `C` be integral and `a` a test
pinning whose simple lifts are generic points of integral points of the base change of `C.B` to
the valuation ring `O` of `K`. If every toral vector with integral coordinates lies in the
geometric lattice, then a vector lies in the geometric lattice exactly when all its chart
coordinates have nonnegative valuation. -/
theorem TestPinning.mem_iff_of_lift (C : LocalLevi π ρ S) (hC : C.Integral) (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hT : ∀ X : ToralPoint D K, (∀ χ, 0 ≤ ν (X χ)) → e.chart.expand (X, 0) ∈ C.geometricLattice)
    (hlift : ∀ j : a.p.base.support, ∃ g ∈ (C.B.baseChange O K).integralPoints,
      AffineWeil.sectionsCoeffEquiv K (extG C.G) g = a.m.simpleLift j)
    (x : Additive (lieKernel C.G K)) :
    x ∈ C.geometricLattice ↔
      (∀ χ, 0 ≤ ν ((e.chart.expand.symm x).1 χ)) ∧ ∀ b, 0 ≤ ν ((e.chart.expand.symm x).2 b) := by
  obtain ⟨I, _, j, φ, -, -, hj⟩ := exists_integralSplitTorus C hC a
  exact a.mem_iff_of_parts e (fun X => ⟨fun h χ => a.toral_nonneg_of_mem e X h χ, hT X⟩)
    (fun b z => a.smul_root_mem_iff_of_lift e O integers_iff hlift b z)
    (fun y hy => a.split_mem e O integers_iff j φ hj hy) x

/-- Under the hypotheses of `TestPinning.mem_iff_of_lift`, both comparisons of
`TestLatticeStatement` hold for the chart of `e`: every system of rational coordinates has
lattice `RationalLie.lattice C.B` at position and depth zero, and every realized transport has
zero shifts. -/
theorem TestPinning.testLattice_of_lift (C : LocalLevi π ρ S) (hC : C.Integral)
    (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hT : ∀ X : ToralPoint D K, (∀ χ, 0 ≤ ν (X χ)) → e.chart.expand (X, 0) ∈ C.geometricLattice)
    (hlift : ∀ j : a.p.base.support, ∃ g ∈ (C.B.baseChange O K).integralPoints,
      AffineWeil.sectionsCoeffEquiv K (extG C.G) g = a.m.simpleLift j) :
    (∀ f : e.chart.Coordinates,
        (f.lattice 0 0 : Set (RationalLie.Space e.chart.G)) = RationalLie.lattice C.B) ∧
      ∀ t, e.chart.Realizes t → ∀ τ b, t.shift τ b = 0 :=
  TestPinning.testLattice_of_expansion (TestPinning.mem_iff_of_lift C hC a e hT hlift)

/-- **Coordinate description of the geometric lattice under the good-prime hypotheses.**
Under the hypotheses of `TestLatticeStatement`, if every toral vector with integral
coordinates lies in the geometric lattice, then a vector lies in the geometric lattice exactly
when all its chart coordinates have nonnegative valuation. The simple lifts are integral by
`TestPinning.exists_integral_simpleLift`; two is nonzero in the residue field because the
residue characteristic is a good prime. -/
theorem TestPinning.mem_iff_of_toral {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hN : Module.finrank ℤ D.X ≤ N) (C : LocalLevi π ρ S) (hC : C.Integral)
    (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hT : ∀ X : ToralPoint D K, (∀ χ, 0 ≤ ν (X χ)) → e.chart.expand (X, 0) ∈ C.geometricLattice)
    (x : Additive (lieKernel C.G K)) :
    x ∈ C.geometricLattice ↔
      (∀ χ, 0 ≤ ν ((e.chart.expand.symm x).1 χ)) ∧ ∀ b, 0 ≤ ν ((e.chart.expand.symm x).2 b) :=
  TestPinning.mem_iff_of_lift C hC a e hT (fun j =>
    TestPinning.exists_integral_simpleLift C hC a
      (InitialExpansion.two_ne_zero_closure A
        (InitialExpansion.two_ne_zero_of_good hp hN (a.L.index j.1).1)) j) x

/-- Under the hypotheses of `TestLatticeStatement`, both comparisons hold for the chart of `e`
as soon as every toral vector with integral coordinates lies in the geometric lattice. -/
theorem TestPinning.testLattice_of_toral {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hN : Module.finrank ℤ D.X ≤ N) (C : LocalLevi π ρ S) (hC : C.Integral)
    (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hT : ∀ X : ToralPoint D K, (∀ χ, 0 ≤ ν (X χ)) → e.chart.expand (X, 0) ∈ C.geometricLattice) :
    (∀ f : e.chart.Coordinates,
        (f.lattice 0 0 : Set (RationalLie.Space e.chart.G)) = RationalLie.lattice C.B) ∧
      ∀ t, e.chart.Realizes t → ∀ τ b, t.shift τ b = 0 :=
  TestPinning.testLattice_of_expansion (TestPinning.mem_iff_of_toral hp hN C hC a e hT)

/-- **Coordinate description of the geometric lattice.** Under the hypotheses of
`TestLatticeStatement`, a vector lies in the geometric lattice exactly when all its chart
coordinates have nonnegative valuation. -/
theorem TestPinning.mem_iff_of_integral {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hN : Module.finrank ℤ D.X ≤ N) (C : LocalLevi π ρ S) (hC : C.Integral)
    (a : TestPinning C) {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (x : Additive (lieKernel C.G K)) :
    x ∈ C.geometricLattice ↔
      (∀ χ, 0 ≤ ν ((e.chart.expand.symm x).1 χ)) ∧ ∀ b, 0 ≤ ν ((e.chart.expand.symm x).2 b) :=
  TestPinning.mem_iff_of_toral hp hN C hC a e (TestPinning.toral_mem_of_integral C hC a e) x

/-- **The hyperspecial Lie lattice and zero shifts.** For a primitive test pinning of an
integral local Levi datum at a good residue characteristic, every system of rational
coordinates of the chart has lattice `RationalLie.lattice C.B` at position and depth zero, and
every realized transport has zero shifts. -/
theorem testLatticeStatement : TestLatticeStatement.{i,x,y,r,u,g} := by
  intro D S k _ _ F _ _ _ _ A B P Γ _ _ π ρ N hp hN C hC a w e
  exact TestPinning.testLattice_of_toral hp hN C hC a e
    (TestPinning.toral_mem_of_integral C hC a e)

end Langlands.Endoscopy.Weighted.Facet
