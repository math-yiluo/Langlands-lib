import Langlands.Endoscopy.Tempered.OrbitalTransferStatement
import Langlands.Endoscopy.Weighted.HyperspecialUnit

/-! Common rays from rational orbits with discriminant weights. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory QuotientIntegration MulAction Weighted Filter

universe g h r

/-- Include the stabilizer in the data so quotient measures at different
representatives can be compared even when the stabilizers agree only by proof. -/
def OrbitTerm.quotientMeasure {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [TopologicalSpace Y] [MulAction G Y] (T : OrbitTerm μ Y) :
    Σ S : Subgroup G, Σ m : MeasurableSpace (LeftQuotient S), @Measure _ m :=
  ⟨stabilizer G T.x, T.space, T.ν⟩

/-- The rational classes correspond by multiplication by `a²`, with the
same stabilizer measures and residual factors. The absolute discriminant
in each weight uses the determinant of the adjoint map modulo its kernel. -/
def OrbitRow.SquareShift {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [LieRing Y] [LieAlgebra F Y] [TopologicalSpace Y] [MulAction G Y]
    (A B : OrbitRow μ Y) (d : ℕ) (a : Fˣ) : Prop :=
  ∃ e : Fin A.count ≃ Fin B.count, ∀ i,
    let T := A.term i
    let U := B.term (e i)
    U.x = a ^ 2 • T.x ∧ U.quotientMeasure = T.quotientMeasure ∧
    Module.finrank F (Y ⧸ LinearMap.ker (LieAlgebra.ad F Y T.x)) = d ∧
    ∃ w : ℂ, T.weight = w * lieDiscriminantFactor F T.x ∧
      U.weight = w * lieDiscriminantFactor F U.x

/-- Compatible square shifts on the two families of rational classes give
the common ray of orbital distributions with the two regular dimensions. -/
def DiscriminantRayStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {Y : Type} [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MulAction G Y] [SMulCommClass G F Y]
    {Z : Type} [LieRing Z] [LieAlgebra F Z] [FiniteDimensional F Z]
    [TopologicalSpace Z] [IsModuleTopology F Z] [MulAction H Z] [SMulCommClass H F Z]
    {R : Type r} (A : R → OrbitRow μ Y) (B : R → OrbitRow ν Z)
    (d d' : ℕ) (q₀ : R) (s : Fˣ),
    (∀ᶠ n : ℕ in atTop, ∃ q, (A q₀).SquareShift (A q) d (s ^ n) ∧
      (B q₀).SquareShift (B q) d' (s ^ n)) →
    CommonRay A B d d' q₀ s

end Langlands.Endoscopy.Tempered
