import Langlands.Endoscopy.Generic.ClassicalInduction
import Langlands.Endoscopy.Generic.OuterExpansion
import Langlands.Endoscopy.Generic.PrincipalDescent
import Langlands.Endoscopy.Generic.TwistedNorm

/-! # Principal data for induction at a tempered table entry -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket
open scoped _root_.Topology Classical

universe u v w i g r o j b h z e a m p k y l q s t f n'

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- The matching relation can be restricted to the chosen projected tests
while preserving all the general linear data of a table entry. -/
def projectedData {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (R : PrincipalTests (D.L x) G H) (π : Module.End ℂ (SchwartzBruhat H)) :
    B.PrincipalData.{u,v,w,i,g,r,o,a} x :=
  { D.gl x with matching := (R.projectedPrincipal π).matching }

/-- A realization of the singleton input of table induction. The full packet
may be relabeled at the specified Whittaker datum. -/
def TablePrincipalStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G) (occ : (X.full w').Occ ≃ (B.packet x).Occ),
    B.Presents x → x.G.Tempered x.ψ → D.ECR1 x →
    (∀ d, (X.full w').label d = (B.packet x).label (occ d)) →
  ∀ (p₀ : ℕ) [Fact p₀.Prime] (E : PadicField.{g} p₀),
    letI := E.canonicalNormedField
    letI := E.canonicalValuativeRel
    letI : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
    ∀ [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
      (ψ : UnitaryAdditiveCharacter E.Carrier) (n : ℕ),
      (∀ x, ψ.complex (σ x) = ψ.complex x) → n + 1 = B.C.dimension (B.P x).blocks →
      let G := GeneralLinear (n + 1) E.Carrier
      letI : MeasurableSpace G := _root_.borel G
      letI : BorelSpace G := ⟨rfl⟩
      let θ := glTwist σ (n + 1) hσ
      ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
        (α : G ≃ₜ* (D.gl x).glGroup.X) (β : X.G ≃ₜ* (B.group x).identity.toSubgroup)
        (ρ : SmoothRep.{0,g,max g y} ℂ G) (ha : IsAdmissible ρ.representation)
        (aρ : ρ.representation.Equiv
          (((D.gl x).glGroup.model (D.gl x).rep).representation.comp α.toMonoidHom))
        (ℓ : glFunctionals ψ n ρ.representation),
        μ.map α = (D.gl x).glGroup.haar → (∀ z, α (θ z) = (D.gl x).twist (α z)) →
        ρ.representation.IsIrreducible → E.canonicalTopologicalData.IsTempered ρ.representation →
        ℓ.val ≠ 0 → (∀ v, ℓ.val (aρ.symm ((D.gl x).extension (aρ v))) = ℓ.val v) →
      ∀ (C : ℕ → CompactType μ) (ψ₀ : UnitaryAdditiveCharacter F)
        {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
        {bV : LinearMap.BilinForm F V} (hs : bV.IsSymm) (hn : bV.Nondegenerate)
        (dV : AdditiveHaarMeasure V) {O : Type m} [Fintype O]
        (A : CharacterGerm.{0,0,m,l} Unit V O) (S : SchwartzBruhat V → SchwartzBruhat G)
        (t₀ : ℕ → Fˣ) (r₀ : O) (d : ℝ),
        let T := pairingFourierSB ψ₀ hs hn dV
        let A₀ : RegularChart G V O :=
          ⟨fun n φ => S (regularDilation A.dim (t₀ n) φ), fun r => (A.regular r).comp T⟩
        Tendsto (fun n => (t₀ n : F)) atTop (𝓝 0) →
        (∀ r, SquareHomogeneous F (A.regular r) A.dim) →
        (∀ j, SquareHomogeneous F (A.lower j) (A.lowerDim j)) →
        (∀ L : TwistedExtension θ ρ.representation,
          (∀ v, aρ (L.op v) = (D.gl x).extension (aρ v)) →
          TwistedGerm A T S (BaseChange.twistedDistribution μ ρ.representation ha L.op.toLinearMap)) →
        CompactType.Approximates C (GeneralLinear.upperUnipotent (n + 1) E.Carrier) (standardCharacter ψ n) →
        CompactType.Stable C → (∀ᶠ n in atTop, (C n).Invariant θ) →
        0 < d → IsolatesCompact A T S θ C r₀ d → LinearIndependent ℂ A₀.regular →
      ∀ {Y : Type} [TopologicalSpace Y] {J : Type p} [Fintype J]
        (M : Expansion.{h,j,0,p,k} X.G X.Q.I Y J) (j₀ : J)
        (π : Module.End ℂ (SchwartzBruhat X.G)),
        let M₀ : RegularChart X.G Y J := ⟨M.chart, fun j => (M.regular j).comp M.fourier⟩
        let R := tablePrincipalTests B D x α β
        Expands X.μ X.Q.characters M → LinearIndependent ℂ M₀.regular →
        (∀ i, M.coeff i j₀ = indicator (Nontrivial (functionals w'.U w'.χ (X.Q.π i)))) →
        (π = 1 ∨ ∃ (a : X.G ≃ₜ* X.G) (τ : Module.End ℂ (SchwartzBruhat Y)),
          π = outerAverage a ∧ Function.Involutive a ∧ OuterCompatible M a τ) →
        (∀ f h, (R.projected π).Matches f h → (X.labels w').Reads (R.connected h) (X.θ h)) →
      ∀ {Z : Type q} [TopologicalSpace Z] {N : Type s} [Fintype N]
        (T' : Module.End ℂ (SchwartzBruhat Z)) (Λ : N → Distribution Z)
        (std : SchwartzBruhat V → SchwartzBruhat Z → Prop)
        (nst : SchwartzBruhat Z → SchwartzBruhat Y → Prop)
        (c γ : ℂ) (Δ : O → ℂ),
        ‖c‖ = 1 → ‖γ‖ = 1 → (∀ r, ‖Δ r‖ = 1) →
        (∀ x, ∃ z, std x z) → (∀ z, ∃ y, nst z y) →
        (∀ x z, std x z → std (γ • T x) (T' z)) →
        (∀ x z, std x z → ∑ b, Λ b z = ∑ r, Δ r * A.regular r x) →
        (∀ z y, nst z y → ∑ j, M₀.regular j y = ∑ b, Λ b (T' z)) →
      ∀ {I : Type t} (D₀ : TwistedTransferDatum.{g,t,f} G θ.toMonoidHom I)
        (SO : I → Distribution X.G) (U : ℕ → I → Distribution Z),
        (∀ (f : SchwartzBruhat G) h, D₀.Matches SO f h → R.Matches f h) →
        (∀ x z, std x z → ∀ᶠ n in atTop, D₀.Matches (U n) (A₀.chart n x) z) →
        (∀ z y, nst z y → ∀ᶠ n in atTop, ∀ i,
          SO i (π (M.chart n ((c * d) • y))) = U n i z) →
      ∀ {L : Type n'} [Group L] [MulAction L J] [MulAction.IsPretransitive L J]
        (adH : L → X.G ≃ₜ* X.G) (adY : L → Y ≃ₜ Y),
        (∀ e j y, M₀.regular j (TestFunction.pullback (adY e) y) = M₀.regular (e • j) y) →
        (∀ e y, ∀ᶠ n in atTop, M.chart n (TestFunction.pullback (adY e) y) =
          TestFunction.pullback (adH e).toHomeomorph (M.chart n y)) →
        (∀ e i h, SO i (π (TestFunction.pullback (adH e).toHomeomorph h)) = SO i (π h)) →
        let L₀ := projectedData B D x R π
        PrincipalInput.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e,a,m,p,k,g,g,y} X w' (B.principal L₀) ∧
        ECR1Statement (X.full w') (B.principal L₀)

end Langlands.Endoscopy.Generic
