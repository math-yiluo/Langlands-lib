import Langlands.Endoscopy.Generic.PrincipalAdjoint
import Langlands.Endoscopy.Generic.PrincipalDescent
import Langlands.Endoscopy.Generic.PrincipalLie
import Langlands.Endoscopy.Generic.PrincipalRowChecks
import Langlands.Endoscopy.Generic.CoupledRows
import Langlands.Endoscopy.Generic.GermGeometry

/-! # Projected principal tests by adjoint action on the ordinary Lie rows -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  MeasureTheory Filter ECR Tempered TraceFormula QuotientIntegration BaseChange
open scoped _root_.Topology

universe u v w i g r o a l h k b z p q j m n s t x y d f

/-- Compute the projected transfers and adjoint tests from Lie row comparisons.
The adjoint action need only preserve the last Lie rows. -/
def PrincipalRowGeometryStatement : Prop :=
  ∀ {Cat : Catalog.{u,v,w}} {Sp : Spectrum.{u,v,w,g,r} Cat} {par : ECR.Parameter.{u,v,w,i} Cat}
    {pr : Principal.{u,v,w,i,g,r,o,a} Sp par}
    {G : Type l} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {L : Type k} [Group L] [TopologicalSpace L] [NonarchimedeanGroup L] [T2Space L]
    [LocallyCompactSpace L] [SecondCountableTopology L] [TotallyDisconnectedSpace L]
    [MeasurableSpace L] [BorelSpace L]
    (R : PrincipalTests pr G L) (π : Module.End ℂ (SchwartzBruhat L)),
    (∀ f, π (π f) = π f) →
    ∀ (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
      (ν₀ : Measure L) [ν₀.IsHaarMeasure] [ν₀.IsMulRightInvariant]
      (θ : G →* G) (d₀ : ℝ) (c : ℂ)
      {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
      {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X] [TopologicalSpace X]
      [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X]
      [MulAction H X] [ContinuousSMul H X] [SMulCommClass H F X]
      {bX : LinearMap.BilinForm F X} (hs : bX.IsSymm) (hn : bX.Nondegenerate)
      (dX : AdditiveHaarMeasure X) (P : ℕ → SchwartzBruhat X → SchwartzBruhat G)
      {O : Type x} [Fintype O] (A₀ : CharacterGerm.{0,0,x,y} Unit X O)
      {J : Type j} {ρ : CharacterFamily.{k,j,m} L J} {O' : Type n} [Fintype O']
      (M : GermModel.{k,j,m,n,s} ψ ν₀ ρ O') [ContinuousSMul L M.Y] [SMulCommClass L F M.Y]
      (t₀ : ℕ → Fˣ) (U : ℕ → SchwartzBruhat M.Y → SchwartzBruhat L)
      {I : Type p} (T : TwistedTransferDatum.{l,p,q} G θ I) (SO : I → Distribution L)
      (q₀ : ℕ → ℂ) (R₀ : ℕ → I → OrbitRow ν X) (D₀ : ℕ → I → OrbitRow ν₀ M.Y),
      0 < d₀ → ‖c‖ = 1 → M.Scaled t₀ U →
      (∀ (f : SchwartzBruhat G) h, T.Matches SO f h → R.Matches f h) →
      (∀ x, ∀ᶠ n in atTop, T.Matches (fun i => (c * d₀ * q₀ n) • (R₀ n i).value) (P n x) x) →
      (∀ y, ∀ᶠ n in atTop, ∀ i, SO i (π (U n y)) = q₀ n * (D₀ n i).value y) →
    ∀ {K' : Type b} [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K']
      [LocallyCompactSpace K'] [SecondCountableTopology K'] [MeasurableSpace K'] [BorelSpace K']
      {η : Measure K'} [η.IsHaarMeasure] [η.IsMulRightInvariant]
      {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
      [CompactOpenExhaustion Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction K' Z]
      [ContinuousSMul K' Z] [T2Space Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
      (dZ : Measure Z) [dZ.IsAddHaarMeasure] {eZ : Z → Z → ℂ} (hZ : IsSelfDualBicharacter eZ)
      {R₁ : Type d} {R₂ : Type f} (A : R₁ → OrbitRow ν X) (B : R₁ → OrbitRow η Z)
      (B' : R₂ → OrbitRow η Z) (C : R₂ → OrbitRow ν₀ M.Y)
      (γ : ℂ) (Δ : O → ℂ) {b b' : ℕ} (χ : X → Fin b → F) (χ' : M.Y → Fin b' → F)
      (r₀ : R₁) (s₀ : R₂) (t : Fˣ),
      letI := IsModuleTopology.isTopologicalAddGroup F X
      letI := IsModuleTopology.isTopologicalAddGroup F M.Y
      ‖γ‖ = 1 → (∀ r, ‖Δ r‖ = 1) →
      CosetVolumes A B → CosetIntegrals A B dX.measure
        (isSelfDualBicharacter_pairingCharacter ψ hs hn) dZ hZ γ →
      CosetVolumes B' C → CosetIntegrals B' C dZ hZ M.dY.measure
        (isSelfDualBicharacter_pairingCharacter ψ M.symm M.nondeg) 1 →
      A₀.InvariantFiber (G := H) χ → M.OrbitFiber χ' →
      Tendsto (fun n : ℕ => ((t : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius t‖ < 1 →
      (A r₀).RegularSlices A₀ t Δ → (C s₀).RegularSlices M.D t (fun _ => 1) →
      (∀ᶠ n in atTop, ∃ (r : R₁) (s : R₂) (a b : ℂ),
        (A r₀).ray A₀.dim t n = a • (A r).value ∧ a • (B r).value = b • (B' s).value ∧
        (C s₀).ray M.D.dim t n = b • (C s).value) →
      (∀ᶠ n in atTop, ∀ i, ∃ (m o : ℕ) (j : Fin m → R₁) (w : Fin o → R₂)
        (a : Fin m → ℂ) (b : Fin o → ℂ),
        RowChecks (Sum.elim (fun _ : Unit => R₀ n i) (A ∘ j)) (Sum.elim (fun _ => 1) (-a)) ∧
        RowChecks (Sum.elim (B ∘ j) (B' ∘ w)) (Sum.elim a (-b)) ∧
        RowChecks (Sum.elim (fun _ : Unit => D₀ n i) (C ∘ w)) (Sum.elim (fun _ => 1) (-b))) →
    ∀ {E : Type t} [Group E] [MulAction E O'] [MulAction.IsPretransitive E O']
      (ad : E → L ≃ₜ* L) (lin : E → M.Y ≃L[F] M.Y) (N : O' → OrbitTerm ν₀ M.Y),
      (∀ r, (N r).x = M.x r) → (∀ r, M.D.regular r = (N r).integral) →
      (∀ a, ∀ᶠ g in 𝓝 (1 : L), lin a (M.e.symm g) = M.e.symm (ad a g)) →
      (∀ a x y, M.β (lin a x) (lin a y) = M.β x y) →
      (∀ a (g : L) x, lin a (g • x) = ad a g • lin a x) →
      (∀ a r, ∃ h : L, lin a (M.x r) = h⁻¹ • M.x (a • r) ∧ OrbitTransport (N r) (N (a • r)) (ad a) h) →
      (∀ a j, RowTransport (C j) (C j) (ad a) (lin a) 1) →
      let A' : RegularChart G X O :=
        ⟨P, fun r => (A₀.regular r).comp (pairingFourierSB ψ hs hn dX)⟩
      let B₀ : RegularChart L M.Y O' :=
        ⟨U, fun r => (M.D.regular r).comp (pairingFourierSB ψ M.symm M.nondeg M.dY)⟩
      M.Orbital ∧ (B₀.projected π).AdjointTests (R.projected π).Matches ∧
      A'.Transfers (B₀.projected π) (R.projected π).Matches d₀ (c * γ) Δ

end Langlands.Endoscopy.Generic
