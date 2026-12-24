import Langlands.Endoscopy.Generic.CoupledRows
import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # Principal comparison by regrouping measured orbital rows -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered Filter

universe g h x i r k l y a b

/-- Map terms of a finite list of rows to a single row, preserving the orbital
measures up to conjugacy. Weights add on each fiber with coefficients `a`. -/
def RefinesRow {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {X : Type x} [TopologicalSpace X] [MulAction H X]
    {n : ℕ} (A : Fin n → OrbitRow ν X) (a : Fin n → ℂ) (R : OrbitRow ν X) : Prop :=
  ∃ p : (Σ j, Fin (A j).count) → Fin R.count,
    (∀ j m, ∃ h : H, ((A j).term m).x = h⁻¹ • (R.term (p ⟨j,m⟩)).x ∧
      OrbitTransport ((A j).term m) (R.term (p ⟨j,m⟩)) (ContinuousMulEquiv.refl H) h) ∧
    ∀ t, (R.term t).weight = ∑ u : {w // p w = t}, a u.val.1 * ((A u.val.1).term u.val.2).weight

/-- The twisted and ordinary chart equations yield a common distribution on
intermediate tests using only comparisons of individual terms and weights. -/
def PrincipalRowTransferStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {θ : G →* G} {I : Type i}
    (T : TwistedTransferDatum.{g,i,r} G θ I)
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {X : Type x} [TopologicalSpace X] [MulAction H X]
    {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {η : Measure K}
    {Z : Type} [TopologicalSpace Z] [MulAction K Z]
    {L : Type l} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] {ν₀ : Measure L}
    {Y : Type y} [TopologicalSpace Y] [MulAction L Y]
    (P : ℕ → SchwartzBruhat X → SchwartzBruhat G) (M : ℕ → SchwartzBruhat Y → SchwartzBruhat L)
    (π : Module.End ℂ (SchwartzBruhat L)) (SO : I → Distribution L) (s : ℂ) (q : ℕ → ℂ)
    (R : ℕ → I → OrbitRow ν X) (D : ℕ → I → OrbitRow ν₀ Y)
    {J : Type a} {W : Type b} (A : J → OrbitRow ν X) (B : J → OrbitRow η Z)
    (B' : W → OrbitRow η Z) (C : W → OrbitRow ν₀ Y),
    (∀ x, ∀ᶠ n in atTop, T.Matches (fun i => (s * q n) • (R n i).value) (P n x) x) →
    (∀ y, ∀ᶠ n in atTop, ∀ i, SO i (π (M n y)) = q n * (D n i).value y) →
    (∀ᶠ n in atTop, ∀ i, ∃ (m : ℕ) (j : Fin m → J) (w : Fin m → W) (a z : Fin m → ℂ),
      RefinesRow (A ∘ j) a (R n i) ∧
      (∀ t, RowTransport (B (j t)) (B' (w t)) (ContinuousMulEquiv.refl K) id (z t)) ∧
      RefinesRow (C ∘ w) (fun t => a t * z t) (D n i)) →
    ∃ U : ℕ → I → Distribution Z,
      (∀ x v, LieMatches A B x v → ∀ᶠ n in atTop, T.Matches (U n) (P n x) v) ∧
      (∀ v y, LieMatches B' C v y → ∀ᶠ n in atTop, ∀ i, SO i (π (M n (s • y))) = U n i v)

end Langlands.Endoscopy.Generic
