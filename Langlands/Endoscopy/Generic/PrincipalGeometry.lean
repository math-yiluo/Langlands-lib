import Langlands.Endoscopy.Generic.PrincipalAdjoint
import Langlands.Endoscopy.Generic.PrincipalDescent
import Langlands.Endoscopy.Generic.PrincipalLie
import Langlands.Endoscopy.Generic.PrincipalRows

/-! # Principal comparison for a packet table from geometric transfer data -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  MeasureTheory Filter ECR Tempered TraceFormula QuotientIntegration BaseChange
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w i g r o a l h k b z p q j m n s t x y d f b₀

/-- Transfer for the normalized charts of the two character expansions,
with the adjoint tests on the projected ordinary side. -/
def PrincipalGeometryStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (Q : PacketTable.{u,v,w,i,g,r,o} K) (D : Q.Transfers.{u,v,w,i,g,r,o,a}) (key : Key K)
    {G : Type l} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H] [T2Space H]
    [LocallyCompactSpace H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {L : Type k} [Group L] [TopologicalSpace L] [NonarchimedeanGroup L] [T2Space L]
    [LocallyCompactSpace L] [SigmaCompactSpace L] [TotallyDisconnectedSpace L]
    [MeasurableSpace L] [BorelSpace L]
    (α : G ≃ₜ* (D.gl key).glGroup.X) (β : L ≃ₜ* (Q.group key).identity.toSubgroup)
    (π : Module.End ℂ (SchwartzBruhat L)),
    let R := tablePrincipalTests Q D key α β
    D.ECR1 key → (∀ f, π (π f) = π f) →
    ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
      (ν : Measure H) [ν.IsHaarMeasure] (ν₀ : Measure L) [ν₀.IsHaarMeasure]
      (θ : MulAut G) (ι : H →* G) (V : Set H) (δ τ : ℝ) (c : ℂ)
      (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G) (u₀ : SchwartzBruhat G)
      {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
      {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X] [TopologicalSpace X]
      [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X]
      [MulAction H X] [ContinuousSMul H X] [SMulCommClass H F X]
      {bX : LinearMap.BilinForm F X} (hs : bX.IsSymm) (hn : bX.Nondegenerate)
      (dX : AdditiveHaarMeasure X) (e : OpenPartialHomeomorph X H)
      {O : Type x} [Fintype O] (A₀ : CharacterGerm.{0,0,x,y} Unit X O)
      {J : Type j} {ρ : CharacterFamily.{k,j,m} L J} {O' : Type n} [Fintype O']
      (M : GermModel.{k,j,m,n,s} ψ ν₀ ρ O') [ContinuousSMul L M.Y] [SMulCommClass L F M.Y]
      (t₀ : ℕ → Fˣ) (U : ℕ → SchwartzBruhat M.Y → SchwartzBruhat L)
      {I : Type p} (T : TwistedTransferDatum.{l,p,q} G θ.toMonoidHom I)
      (orb : ∀ i, T.Rep i → Option (ChartOrbit ν e)) (κ : ∀ i, T.Rep i → ℂ)
      (SO : I → Distribution L),
      Continuous θ → Continuous ι → TwistedFibers ν θ ι V δ P → Distribution.ofMeasure μ u₀ = 1 →
      0 < δ → 0 < τ → ‖c‖ = 1 → 0 ∈ e.source → Tendsto (fun n => (t₀ n : F)) atTop (𝓝 0) →
      M.Scaled t₀ U → T.IsNormalized μ → ChartOrbit.Compatible (θ := θ) T ι V δ τ c orb κ →
      (∀ (f : SchwartzBruhat G) h, T.Matches SO f h → R.Matches f h) →
    ∀ {K' : Type b} [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K']
      [MeasurableSpace K'] [BorelSpace K'] {η : Measure K'}
      {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
      [CompactOpenExhaustion Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction K' Z]
      (dZ : Measure Z) [dZ.IsAddHaarMeasure] {eZ : Z → Z → ℂ} (hZ : IsSelfDualBicharacter eZ)
      {R₁ : Type d} {R₂ : Type f} (A : R₁ → OrbitRow ν X) (B : R₁ → OrbitRow η Z)
      (B' : R₂ → OrbitRow η Z) (C : R₂ → OrbitRow ν₀ M.Y)
      (γ : ℂ) (Δ : O → ℂ) (rank : ℕ) {b b' : ℕ} (χ : X → Fin b → F) (χ' : M.Y → Fin b' → F)
      (r₀ : R₁) (s₀ : R₂) (t : Fˣ),
      letI := IsModuleTopology.isTopologicalAddGroup F X
      letI := IsModuleTopology.isTopologicalAddGroup F M.Y
      ‖γ‖ = 1 → (∀ r, ‖Δ r‖ = 1) →
      CosetVolumes A B → CosetIntegrals A B dX.measure
        (isSelfDualBicharacter_pairingCharacter ψ hs hn) dZ hZ γ →
      CosetVolumes B' C → CosetIntegrals B' C dZ hZ M.dY.measure
        (isSelfDualBicharacter_pairingCharacter ψ M.symm M.nondeg) 1 →
      A₀.InvariantFiber (G := H) χ → M.D.InvariantFiber (G := L) χ' →
      Tendsto (fun n : ℕ => ((t : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius t‖ < 1 →
      (A r₀).RegularSlices A₀ t Δ → (C s₀).RegularSlices M.D t (fun _ => 1) →
      (∀ᶠ n in atTop, ∃ (r : R₁) (s : R₂) (a b : ℂ),
        (A r₀).ray A₀.dim t n = a • (A r).value ∧ a • (B r).value = b • (B' s).value ∧
        (C s₀).ray M.D.dim t n = b • (C s).value) →
      Module.finrank F X = A₀.dim + rank → Module.finrank F M.Y = M.D.dim + rank →
      (∃ W ∈ 𝓝 (1 : L), ∀ᶠ n in atTop, ∀ i, ∃ (r : R₁) (s : R₂) (a b : ℂ) (v : (C s).Classes),
        ChartOrbit.Presents (orb i) (κ i) (t₀ n) A₀.dim a (A r) ∧
        a • (B r).value = b • (B' s).value ∧
        (∀ j, (v j).InChartAt M.e M.D.dim (t₀ n)) ∧
        ∀ f : SchwartzBruhat L, Function.support f ⊆ W → SO i (π f) = b * (C s).groupValue v f) →
    ∀ {Ω : Type b₀} [TopologicalSpace Ω] [MulAction L Ω]
      {E : Type t} [Group E] [MulAction E O'] [MulAction.IsPretransitive E O']
      (ad : E → L ≃ₜ* L) (lin : E → M.Y ≃L[F] M.Y) (N : O' → OrbitTerm ν₀ M.Y),
      (∀ r, (N r).x = M.x r) → (∀ r, M.D.regular r = (N r).integral) →
      (∀ a, ∀ᶠ g in 𝓝 (1 : L), lin a (M.e.symm g) = M.e.symm (ad a g)) →
      (∀ a x y, M.β (lin a x) (lin a y) = M.β x y) →
      (∀ a (g : L) x, lin a (g • x) = ad a g • lin a x) →
      (∀ a r, ∃ h : L, lin a (M.x r) = h⁻¹ • M.x (a • r) ∧ OrbitTransport (N r) (N (a • r)) (ad a) h) →
      (∀ a i, ∃ (R' : OrbitRow ν₀ Ω) (v : R'.Classes), GroupRowAction R' v (ad a) ∧
        ∀ f, SO i (π f) = R'.groupValue v f) →
      let A' : RegularChart G X O :=
        ⟨fun n φ => tensorLift e P u₀ (regularDilation A₀.dim (t₀ n) φ),
          fun r => (A₀.regular r).comp (pairingFourierSB ψ hs hn dX)⟩
      let B₀ : RegularChart L M.Y O' :=
        ⟨U, fun r => (M.D.regular r).comp (pairingFourierSB ψ M.symm M.nondeg M.dY)⟩
      ECR1Statement (Q.packet key) (R.projectedPrincipal π) ∧
      (∀ f h, (R.projected π).Matches f h ↔ R.Matches f h ∧ π h = h) ∧
      (B₀.projected π).AdjointTests (R.projected π).Matches ∧
      A'.Transfers (B₀.projected π) (R.projected π).Matches (Real.sqrt τ / Real.sqrt δ) (c * γ) Δ

end Langlands.Endoscopy.Generic
