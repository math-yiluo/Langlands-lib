import Langlands.Endoscopy.Generic.PrincipalRegular
import Langlands.Endoscopy.Tempered.OrbitalTransferStatement
import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # Regular principal comparison from one family of group indices -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered Filter TraceFormula BaseChange QuotientIntegration
open scoped _root_.Topology
universe g h k i j o p b r l m
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace


/-- Moving the chart scale permits the same group matching identity to
compare every sufficiently late pair of ray values. The regular comparison
then applies to Fourier-compatible matches. -/
def PrincipalRayStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {θ : G →* G} {I : Type b}
    (T : TwistedTransferDatum.{g,b,r} G θ I)
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    [LocallyCompactSpace H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure H}
    {L : Type k} [Group L] [TopologicalSpace L] [NonarchimedeanGroup L]
    [LocallyCompactSpace L] [SigmaCompactSpace L] [MeasurableSpace L] [BorelSpace L]
    {η : Measure L}
    {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X] [TopologicalSpace X]
    [IsModuleTopology F X] [MulAction H X] [ContinuousSMul H X] [SMulCommClass H F X]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MulAction L Y] [ContinuousSMul L Y] [SMulCommClass L F Y]
    {J : Type i} {K : Type j} {O : Type o} [Fintype O] {P : Type p} [Fintype P]
    (D : CharacterGerm.{i,0,o,l} J X O) (E : CharacterGerm.{j,0,p,m} K Y P)
    (A : OrbitRow ν X) (B : OrbitRow η Y) (Δ : O → ℂ)
    {a a' : ℕ} (χ : X → Fin a → F) (χ' : Y → Fin a' → F) (s : Fˣ) (rank : ℕ),
    Module.finrank F X = D.dim + rank → Module.finrank F Y = E.dim + rank →
    D.InvariantFiber (G := H) χ → E.InvariantFiber (G := L) χ' →
    Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius s‖ < 1 →
    A.RegularSlices D s Δ → B.RegularSlices E s (fun _ => 1) →
    ∀ (U : SchwartzBruhat X → SchwartzBruhat G) (V : SchwartzBruhat Y → SchwartzBruhat L)
      (SO : I → Distribution L) (t : ℕ → Fˣ) (c : ℂ) (d : ℝ),
      let q := fun u : Fˣ => ((dilationRadius u ^ 2) ^ rank)⁻¹
      let u := fun (n l : ℕ) => t l * s ^ n
      (∀ᶠ n in atTop, ∃ α : ℕ → I,
        (∀ x, ∀ᶠ l in atTop, c * d * q (u n l) * A.value x =
          ∑ k, T.factor (α l) (T.rep (α l) k) * twistedOrbitalIntegral θ
            (T.rep (α l) k) (T.quotientMeasure (T.rep (α l) k)) (U (regularDilation D.dim (u n l) x))) ∧
        (∀ y, ∀ᶠ l in atTop, SO (α l) (V (regularDilation E.dim (u n l) y)) =
          q (u n l) * B.value y)) →
      let X₀ := fun l x => U (regularDilation D.dim (t l) x)
      let Y₀ := fun l y => V (regularDilation E.dim (t l) y)
      let matchAt := fun x y => ∀ᶠ l in atTop, T.Matches SO (X₀ l x) (Y₀ l y)
      (∀ x y, matchAt x y →
        (∀ᶠ n in atTop, B.ray E.dim s n y = c * d * A.ray D.dim s n x) ∧
        ∑ j, E.regular j y = c * d * ∑ i, Δ i * D.regular i x) ∧
      ∀ (R : Module.End ℂ (SchwartzBruhat X)) (S : Module.End ℂ (SchwartzBruhat Y)) (γ : ℂ),
        0 < d → ‖c‖ = 1 → ‖γ‖ = 1 → (∀ i, ‖Δ i‖ = 1) →
        (∀ x, ∃ y, matchAt x y ∧ matchAt (γ • R x) (S y)) →
        let C : RegularChart G X O := ⟨X₀,fun i => (D.regular i).comp R⟩
        let C' : RegularChart L Y P := ⟨Y₀,fun j => (E.regular j).comp S⟩
        C.Transfers C' (fun f h => T.Matches SO f h) d (c * γ) Δ

end Langlands.Endoscopy.Generic
