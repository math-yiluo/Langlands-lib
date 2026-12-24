import Langlands.Endoscopy.Generic.OrbitTensor
import Langlands.Endoscopy.Generic.TensorGerm
import Langlands.Endoscopy.Tempered.RegularRayStatement

/-! # Regular orbital slices for a product endoscopic group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory

universe g h i j o p k l

/-- A row indexed by all pairs, with the product normalization term by term. -/
def TensorRow {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    [SecondCountableTopology G] [SecondCountableTopology H]
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    [MulAction G Y] [MulAction H Z] [MulAction (G × H) (Y × Z)]
    (A : OrbitRow μ Y) (B : OrbitRow ν Z) (T : OrbitRow (μ.prod ν) (Y × Z)) : Prop :=
  ∃ e : Fin A.count × Fin B.count ≃ Fin T.count,
    ∀ a b, TensorTerm (A.term a) (B.term b) (T.term (e (a,b)))

/-- The product row carries the tensor distribution. Isolating slices at a
common scale give isolating slices for the tensor character germ. -/
def TensorSlicesStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    [LocallyCompactSpace Y] [LocallyCompactSpace Z]
    [TotallyDisconnectedSpace Y] [TotallyDisconnectedSpace Z]
    [MulAction G Y] [MulAction H Z] [MulAction (G × H) (Y × Z)]
    [ContinuousSMul G Y] [ContinuousSMul H Z],
    (∀ (g : G × H) (x : Y × Z), g • x = (g.1 • x.1, g.2 • x.2)) →
    ∀ (A : OrbitRow μ Y) (B : OrbitRow ν Z),
    (∃ T, TensorRow A B T) ∧
    ∀ T, TensorRow A B T → T.value = Distribution.tensor A.value B.value ∧
      ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
        [AddCommGroup Y] [Module F Y] [IsModuleTopology F Y]
        [AddCommGroup Z] [Module F Z] [IsModuleTopology F Z]
        {I : Type i} {J : Type j} {O : Type o} {P : Type p} [Fintype O] [Fintype P]
        (D : CharacterGerm.{i,0,o,k} I Y O) (E : CharacterGerm.{j,0,p,l} J Z P)
        (s : Fˣ) (Δ : O → ℂ) (Δ' : P → ℂ),
        A.RegularSlices D s Δ → B.RegularSlices E s Δ' →
          T.RegularSlices (tensorGermData D E) s (fun a => Δ a.1 * Δ' a.2)

end Langlands.Endoscopy.Generic
