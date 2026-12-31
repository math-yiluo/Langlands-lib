import Langlands.Endoscopy.Generic.PrincipalRegular
import Langlands.Endoscopy.Generic.TailCosets
import Langlands.Endoscopy.Tempered.OrbitalTransferStatement

/-! # Regular comparison from finite matching systems on shifted rays -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered Filter
open scoped _root_.Topology
universe g w h k i j o p b l m

set_option maxHeartbeats 800000 in
/-- Ordinary matches use all group rows. The Fourier comparison only needs
one row at each level for each shift, weighted by a common root factor
in the two orbital formulas. -/
def PrincipalCosetsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [TopologicalSpace G] {W : Type w} [TopologicalSpace W] {I : Type b}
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
    ∀ (U : SchwartzBruhat X → SchwartzBruhat G) (V : SchwartzBruhat Y → SchwartzBruhat W)
      (M : SchwartzBruhat G → SchwartzBruhat W → Prop)
      (T : I → SchwartzBruhat G → ℂ) (Z : I → SchwartzBruhat W → ℂ),
      (∀ f h, (∀ i, T i f = Z i h) → M f h) →
      ∀ (t : ℕ → Fˣ) (α : ℕ → ℕ → I) (b : I → ℂ) (c : ℂ) (d : ℝ),
      let q := fun u : Fˣ => ((dilationRadius u ^ 2) ^ rank)⁻¹
      let u := fun (n l : ℕ) => t l * s ^ n
      (∀ᶠ n in atTop,
        (∀ x, ∀ᶠ l in atTop, c * d * q (u n l) * A.value x =
          b (α n l) * T (α n l) (U (regularDilation D.dim (u n l) x))) ∧
        (∀ y, ∀ᶠ l in atTop, b (α n l) * Z (α n l) (V (regularDilation E.dim (u n l) y)) =
          q (u n l) * B.value y)) →
      let X₀ := fun l x => U (regularDilation D.dim (t l) x)
      let Y₀ := fun l y => V (regularDilation E.dim (t l) y)
      EventuallyLinear (fun l i x => T i (X₀ l x)) →
      EventuallyLinear (fun l i y => Z i (Y₀ l y)) →
      ∀ (R : Module.End ℂ (SchwartzBruhat X)) (S : Module.End ℂ (SchwartzBruhat Y)) (γ : ℂ),
        0 < d → ‖c‖ = 1 → ‖γ‖ = 1 → (∀ i, ‖Δ i‖ = 1) →
        letI := IsModuleTopology.isTopologicalAddGroup F X
        letI := IsModuleTopology.isTopologicalAddGroup F Y
        let TX := fun (j : Option ℕ) (l : ℕ) (i : I) (x : SchwartzBruhat X) =>
          j.elim (T i (X₀ l x)) (fun n => T (α n l) (X₀ l (γ • R x)))
        let ZY := fun (j : Option ℕ) (l : ℕ) (i : I) (y : SchwartzBruhat Y) =>
          j.elim (Z i (Y₀ l y)) (fun n => Z (α n l) (Y₀ l (S y)))
        TailCosets (I := fun _ => I) TX ZY →
        let C : RegularChart G X O := ⟨X₀,fun i => (D.regular i).comp R⟩
        let C' : RegularChart W Y P := ⟨Y₀,fun j => (E.regular j).comp S⟩
        C.Transfers C' M d (c * γ) Δ

end Langlands.Endoscopy.Generic
