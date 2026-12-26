import Langlands.Endoscopy.Generic.RowChecks
import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # Finite orbital tests for the principal comparison -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered Filter

universe g h x i r k l y a b z

/-- Each endpoint and the intermediate space require only finite checks on
isolating indicators, with independent lists of the two kinds of equations. -/
def PrincipalRowChecksStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {θ : G →* G} {I : Type i}
    (T : TwistedTransferDatum.{g,i,r} G θ I)
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {X : Type x} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [MulAction H X] [ContinuousSMul H X]
    {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {η : Measure K}
    [η.IsHaarMeasure] [η.IsMulRightInvariant]
    {Z : Type z} [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
    [MulAction K Z] [ContinuousSMul K Z]
    {L : Type l} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L] {ν₀ : Measure L}
    [ν₀.IsHaarMeasure] [ν₀.IsMulRightInvariant]
    {Y : Type y} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [MulAction L Y] [ContinuousSMul L Y]
    (P : ℕ → SchwartzBruhat X → SchwartzBruhat G) (M : ℕ → SchwartzBruhat Y → SchwartzBruhat L)
    (π : Module.End ℂ (SchwartzBruhat L)) (SO : I → Distribution L) (s : ℂ) (q : ℕ → ℂ)
    (R : ℕ → I → OrbitRow ν X) (D : ℕ → I → OrbitRow ν₀ Y)
    {J : Type a} {W : Type b} (A : J → OrbitRow ν X) (B : J → OrbitRow η Z)
    (B' : W → OrbitRow η Z) (C : W → OrbitRow ν₀ Y),
    (∀ x, ∀ᶠ n in atTop, T.Matches (fun i => (s * q n) • (R n i).value) (P n x) x) →
    (∀ y, ∀ᶠ n in atTop, ∀ i, SO i (π (M n y)) = q n * (D n i).value y) →
    (∀ᶠ n in atTop, ∀ i, ∃ (m o : ℕ) (j : Fin m → J) (w : Fin o → W)
      (a : Fin m → ℂ) (b : Fin o → ℂ),
      RowChecks (Sum.elim (fun _ : Unit => R n i) (A ∘ j)) (Sum.elim (fun _ => 1) (-a)) ∧
      RowChecks (Sum.elim (B ∘ j) (B' ∘ w)) (Sum.elim a (-b)) ∧
      RowChecks (Sum.elim (fun _ : Unit => D n i) (C ∘ w)) (Sum.elim (fun _ => 1) (-b))) →
    ∃ U : ℕ → I → Distribution Z,
      (∀ x v, LieMatches A B x v → ∀ᶠ n in atTop, T.Matches (U n) (P n x) v) ∧
      (∀ v y, LieMatches B' C v y → ∀ᶠ n in atTop, ∀ i, SO i (π (M n (s • y))) = U n i v)

end Langlands.Endoscopy.Generic
