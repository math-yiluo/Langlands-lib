import Langlands.Endoscopy.Generic.PrincipalCalibration
import Langlands.Endoscopy.Generic.SignedTests
import Langlands.Endoscopy.Classical.UnitaryParabolic

/-! # Principal calibration from a signed matrix realization of the table lift -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket
open NormedSpace QuasiSplitUnitary
open scoped _root_.Topology Classical _root_.Matrix.Norms.Elementwise

universe u v w i r o j b h z e a p k y q

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option maxHeartbeats 1200000 in
/-- Construct the signed twisted chart and reduce principal calibration to
ordinary germ data and comparison on that chart. -/
def SignedCalibrationStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,0,r,o} K) (D : B.Transfers.{u,v,w,i,0,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,0,r+1,o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G) (H : TableChart B X w')
    (occ : (X.full w').Occ ≃ (B.packet x).Occ),
    (∀ d, (X.full w').label d = (B.packet x).label (occ d)) →
  ∀ (p₀ : ℕ) [Fact p₀.Prime] (E : PadicField.{0} p₀),
    letI := E.canonicalNormedField
    letI := E.canonicalValuativeRel
    letI : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
    ∀ [NormedAlgebra F E.Carrier] [FiniteDimensional F E.Carrier]
      (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
      (ψ₀ : UnitaryAdditiveCharacter F) (n : ℕ),
      letI : IsModuleTopology F E.Carrier := isModuleTopologyOfFiniteDimensional
      let ψ := ψ₀.tracePullback (E := E.Carrier)
      let G := GeneralLinear (n + 1) E.Carrier
      letI : MeasurableSpace G := _root_.borel G
      letI : BorelSpace G := ⟨rfl⟩
      let θ := glTwist σ (n + 1) hσ
      ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
        (α : G ≃ₜ* (D.gl x).glGroup.X)
        {Vρ : Type y} [AddCommGroup Vρ] [Module ℂ Vρ]
        (ρ : Representation ℂ G Vρ) (_ha : IsAdmissible ρ)
        (aρ : ρ.Equiv
          (((D.gl x).glGroup.model (D.gl x).rep).representation.comp α.toMonoidHom))
        (ℓ : glFunctionals ψ n ρ),
        μ.map α = (D.gl x).glGroup.haar → (∀ z, α (θ z) = (D.gl x).twist (α z)) →
        ρ.IsIrreducible →
        ℓ.val ≠ 0 → (∀ v, ℓ.val (aρ.symm ((D.gl x).extension (aρ v))) = ℓ.val v) →
        let Hθ := groupOf σ (n+1)
        let ι := Hθ.subtype
        let T := signedFixed σ (n+1)
        let i := T.subtype
        letI : IsModuleTopology F T := isModuleTopologyOfFiniteDimensional
        letI : MeasurableSpace Hθ := _root_.borel _
        letI : BorelSpace Hθ := ⟨rfl⟩
        letI : MeasurableSpace T := _root_.borel _
        letI : BorelSpace T := ⟨rfl⟩
        let X₁ := signedMovingUpper σ (n+1)
        let X₂ := signedMovingLower σ (n+1)
        let m := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
        let δ := m ^ Module.finrank F (X₁ × X₂)
        let τ := m ^ (Module.finrank F X₂ - Module.finrank F X₁)
        let d := Real.sqrt τ / Real.sqrt δ
        ∀ dT : AdditiveHaarMeasure T,
        ∃ (_ : MulAction Hθ T) (z : T) (ν : Measure Hθ)
          (V : Set Hθ) (eθ : OpenPartialHomeomorph T Hθ) (β : LinearMap.BilinForm F T)
          (hs : β.IsSymm) (hn : β.Nondegenerate) (t₀ : ℕ → Fˣ)
          (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat Hθ →ₗ[ℂ] SchwartzBruhat G)
          (u : SchwartzBruhat G) (O : Type) (_ : Fintype O)
          (A : CharacterGerm.{0,0,0,0} Unit T O) (r₀ : O),
          let Rθ := pairingFourierSB ψ₀ hs hn dT
          let S := tensorLift eθ P u
          let A₀ : RegularChart G T O :=
            ⟨fun n φ => S (regularDilation A.dim (t₀ n) φ), fun r => (A.regular r).comp Rθ⟩
          (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) ∧ ContinuousSMul Hθ T ∧
          i z = oppositeUnitShift (n+1) E.Carrier ∧ ν.IsHaarMeasure ∧ ν.IsMulRightInvariant ∧
          IsClopen V ∧ 1 ∈ V ∧ (∀ j h : Hθ, j * h * j⁻¹ ∈ V ↔ h ∈ V) ∧
          0 ∈ eθ.source ∧ eθ 0 = 1 ∧ eθ.target ⊆ V ∧
          (∀ v ∈ eθ.source, (ι (eθ v)).val = exp (i v)) ∧
          (∀ v w, β v w = signedTraceForm F E.Carrier (n+1) (i v) (i w)) ∧
          Tendsto (fun n => (t₀ n : F)) atTop (𝓝 0) ∧ 0 < d ∧
          IsTwistedPush μ ν θ ι V P ∧ TwistedFibers ν θ ι V δ P ∧
          Distribution.ofMeasure μ u = 1 ∧ SignedGermData ν i z A r₀ ∧
          (∀ a, SquareHomogeneous F (A.regular a) A.dim) ∧
          (∀ j, SquareHomogeneous F (A.lower j) (A.lowerDim j)) ∧
          LinearIndependent ℂ A₀.regular ∧
          ∀ {J : Type p} [Fintype J] (M : GermModel.{h,j,z,p,k} ψ₀ X.μ X.Q.characters J)
            [ContinuousSMul X.G M.Y] {b' : ℕ} (f : M.Y → Fin b' → F)
            (U : ℕ → SchwartzBruhat M.Y → SchwartzBruhat X.G)
            (c : ℂ) (Δ : O → ℂ),
            let R := (tablePrincipalTests B D x α H.β).projected H.projection
            let M₀ : RegularChart X.G M.Y J :=
              ⟨U, fun j => (M.D.regular j).comp (pairingFourierSB ψ₀ M.symm M.nondeg M.dY)⟩
            M.OrbitFiber f → M.Orbital → M.Scaled t₀ U →
            (B.C.kind (B.P x).group = .evenO → ∃ τ : Module.End ℂ (SchwartzBruhat M.Y),
              OuterCompatible (M.expansion t₀ U) H.c τ) →
            (M₀.projected H.projection).AdjointTests R.Matches →
            A₀.Transfers (M₀.projected H.projection) R.Matches d c Δ →
            ∀ j₀, WhittakerLattices.{h,0,0,q} X.μ w'.U w'.χ ψ₀ M.symm M.nondeg M.dY M.e
              (M.x j₀) (M.D.regular j₀) M.D.dim →
            PrincipalCalibration.{u,v,w,i,0,r,o,j,b,h,z,e,a,0,p,k,y,0,q} B D x X w'

end Langlands.Endoscopy.Generic
