import Langlands.Endoscopy.Tempered.RegularRayStatement

/-! # Changes of group and Lie coordinates for orbital rows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis Hecke.TestFunction

universe g h y z f q i o k

/-- Change both the group and the vector space before the comparison of regular
orbits. The same measured rows work for distributions, slices and chart tests. -/
def OrbitCoordinatesStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {du : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {dv : Measure H}
    {Y : Type y} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [MulAction G Y]
    {Z : Type z} [AddCommGroup Z] [Module F Z] [TopologicalSpace Z] [IsModuleTopology F Z]
    [MulAction H Z]
    (b : G ≃ₜ* H) (a : Y ≃L[F] Z), du.map b = dv →
    (∀ g y, b g • a y = a (g • y)) →
    ∀ {Q : Type q} (A : Q → OrbitRow du Y), ∃ B : Q → OrbitRow dv Z,
    (∀ j φ, (B j).value φ = (A j).value (pullback a.toHomeomorph φ)) ∧
    (∀ {I : Type i} {O : Type o} (D : CharacterGerm.{i,y,o,k} I Y O)
        (D' : CharacterGerm.{i,z,o,k} I Z O), D'.dim = D.dim →
      (∀ r φ, D'.regular r φ = D.regular r (pullback a.toHomeomorph φ)) →
      ∀ j (s : Fˣ) Δ, (A j).RegularSlices D s Δ → (B j).RegularSlices D' s Δ) ∧
    ∀ (e : OpenPartialHomeomorph Y G) (e' : OpenPartialHomeomorph Z H),
      (∀ y, a y ∈ e'.source ↔ y ∈ e.source) → (∀ y ∈ e.source, e' (a y) = b (e y)) →
      ∀ j (d : ℕ) (t : Fˣ) (c : (A j).Classes), (∀ l, (c l).InChartAt e d t) →
      ∃ c' : (B j).Classes, (∀ l, (c' l).InChartAt e' d t) ∧
        ∀ φ, (B j).groupValue c' φ = (A j).groupValue c (pullback b.toHomeomorph φ)

end Langlands.Endoscopy.Generic
