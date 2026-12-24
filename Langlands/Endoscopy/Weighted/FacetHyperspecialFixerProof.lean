import Langlands.Endoscopy.Weighted.FacetHyperspecialFixer
import Langlands.Endoscopy.Weighted.FacetHyperspecialDescent
import Langlands.Endoscopy.Weighted.LatticeStabilizerIntegral
import Langlands.Endoscopy.Weighted.FacetHyperspecialLatticeProof
import Langlands.Endoscopy.Weighted.FacetHyperspecialToral

/-! # The height-zero fixer of the origin of the test chart is the model subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe i x y r u g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

/-- Integrality of the chart coordinates is the depth-zero box at the origin. -/
theorem splitBound_zero_iff_of_expansion {C : LocalLevi π ρ S} {a : TestPinning C}
    {w : Words (Set.univ : Set D.I)} {e : (a.data P).Expansion w}
    (h : ∀ x, x ∈ C.geometricLattice ↔
      (∀ χ, 0 ≤ ν ((e.chart.expand.symm x).1 χ)) ∧ ∀ b, 0 ≤ ν ((e.chart.expand.symm x).2 b))
    (X : Additive (lieKernel C.G K)) :
    e.chart.splitBound 0 0 X ↔ X ∈ C.geometricLattice := by
  rw [h]
  simp only [Chart.splitBound, Chart.rootDepth_zero, Rat.cast_zero, WithTop.coe_zero]

/-- A rational point fixing the origin of a test chart whose depth-zero box is
the geometric lattice lies in the model subgroup. -/
theorem mem_integralPoints_of_fixes_zero {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hA : ∀ X, e.chart.splitBound 0 0 X ↔ X ∈ C.geometricLattice)
    {g : rationalPoints C.G} (hg : e.chart.Fixes 0 g) : g ∈ C.B.integralPoints :=
  (RationalLie.mem_integralPoints_iff C.redG C.B C.special C.smooth g).2
    ⟨((Chart.fixes_zero_iff e.chart g).mp hg).1,
      smul_mem_lattice_of_fixes_zero a e hA
        (LocalModel.extend_mem_geometricLattice_iff C.B C.smooth) hg⟩

/-- On a test chart whose depth-zero box at the origin is the geometric
lattice, the model subgroup is the fixer of the origin. -/
theorem mem_integralPoints_iff_fixes_zero {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hA : ∀ X, e.chart.splitBound 0 0 X ↔ X ∈ C.geometricLattice) (g : rationalPoints C.G) :
    g ∈ C.B.integralPoints ↔ e.chart.Fixes 0 g :=
  ⟨fixes_zero_of_mem_integralPoints a e hA, mem_integralPoints_of_fixes_zero a e hA⟩

/-- **The full Lie fixer at the origin is the model subgroup.** For an integral local Levi datum
and a test chart at good residue characteristic, the rational points of the model over the
valuation ring are exactly the rational points fixing the origin of the chart. -/
theorem testFixer : TestFixerStatement.{i,x,y,r,u,g} := by
  intro D S k _ _ F _ _ _ _ A B P Γ _ _ π ρ N hp hN C hC a w e g
  exact mem_integralPoints_iff_fixes_zero a e
    (splitBound_zero_iff_of_expansion
      (TestPinning.mem_iff_of_toral hp hN C hC a e (TestPinning.toral_mem_of_integral C hC a e))) g

end Langlands.Endoscopy.Weighted.Facet
