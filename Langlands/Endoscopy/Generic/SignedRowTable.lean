import Langlands.Endoscopy.Generic.PrincipalCalibration
import Langlands.Endoscopy.Generic.SignedTests
import Langlands.Endoscopy.Generic.SignedCone
import Langlands.Endoscopy.Generic.SignedNormRows
import Langlands.Endoscopy.Classical.UnitaryParabolic
import Langlands.Endoscopy.Generic.PrincipalRowGeometry
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement
import Langlands.Endoscopy.Tempered.WhittakerRayStatement

/-! # Principal calibration from a self-dual signed row and Lie comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket
open Weighted QuotientIntegration BaseChange NormedSpace QuasiSplitUnitary MulAction TraceFormula
open scoped _root_.Topology NNReal Classical _root_.Matrix.Norms.Elementwise

universe u v w i r o j b h z e a p k y q l m₀ g₁ z₁ i₁ i₂ h₁

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option maxHeartbeats 6200000 in
/-- Construct the signed chart and both its twisted matching rows and its
self-dual rows. The Lie comparisons, ordinary data and finite row tests
then suffice for principal calibration at this table key. -/
def SignedRowTableStatement : Prop :=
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
        ∃ (_ : MulAction Hθ T) (_ : ContinuousSMul Hθ T) (z : T) (ν : Measure Hθ)
          (V : Set Hθ) (eθ : OpenPartialHomeomorph T Hθ) (β : LinearMap.BilinForm F T)
          (hs : β.IsSymm) (hn : β.Nondegenerate) (t₀ : ℕ → Fˣ)
          (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat Hθ →ₗ[ℂ] SchwartzBruhat G)
          (u : SchwartzBruhat G) (O : Type) (_ : Fintype O)
          (Γ : CharacterGerm.{0,0,0,0} Unit T O) (r₀ : O) (b₀ : ℕ) (ξ : T → Fin b₀ → F)
          (Ω : Set T) (dT : AdditiveHaarMeasure T) (D₁ : T → T →ₗ[F] T)
          (N₁ : O → OrbitTerm ν T),
          let S := tensorLift eθ P u
          let rank := Module.finrank F (LinearMap.ker
            ((LinearMap.mulLeft F (i z) - LinearMap.mulRight F (i z)).comp i))
          let lift := fun n φ => S (regularDilation Γ.dim (t₀ n) φ)
          (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) ∧ SMulCommClass Hθ F T ∧
          i z = oppositeUnitShift (n+1) E.Carrier ∧ ν.IsHaarMeasure ∧ ν.IsMulRightInvariant ∧
          IsClopen V ∧ 1 ∈ V ∧ (∀ j h : Hθ, j * h * j⁻¹ ∈ V ↔ h ∈ V) ∧
          0 ∈ eθ.source ∧ eθ 0 = 1 ∧ eθ.target ⊆ V ∧
          (∀ v ∈ eθ.source, (ι (eθ v)).val = exp (i v)) ∧
          (∀ v w, β v w = signedTraceForm F E.Carrier (n+1) (i v) (i w)) ∧
          Tendsto (fun n => (t₀ n : F)) atTop (𝓝 0) ∧ 0 < d ∧
          IsTwistedPush μ ν θ ι V P ∧ TwistedFibers ν θ ι V δ P ∧
          Distribution.ofMeasure μ u = 1 ∧ ξ ⁻¹' {ξ 0} = {v | IsNilpotent (i v)} ∧
          Module.finrank F T = Γ.dim + rank ∧ IsOpen Ω ∧ 0 ∈ Ω ∧ Ω ⊆ eθ.source ∧
          dT.measure = pairingSelfDualMeasure ψ₀ β ∧
          (∀ y w, i (D₁ y w) = i y * i w - i w * i y) ∧
          (N₁ r₀).x = z ∧ (∀ r, Γ.regular r = (N₁ r).integral) ∧
          ∀ {I : Type l} (D₀ : TwistedTransferDatum.{0,l,m₀} G θ.toMonoidHom I)
            (N : I → G → Prop) (c : ℂ),
            D₀.IsNormalized μ → IsClassSystem θ.toMonoidHom N D₀.rep →
            (∀ γ k, let y := D₀.rep γ k
              IsSeparable E.Carrier (y * θ y).val) → ‖c‖ = 1 →
            let q₀ := fun l => ((dilationRadius (t₀ l) ^ 2) ^ rank)⁻¹
            ∃ R : ℕ → I → OrbitRow ν T,
              (∀ l γ, let A := R l γ
                ∃ idx : Fin A.count ↪ D₀.Rep γ,
                  (∀ j, j ∈ Set.range idx ↔ ∃ v ∈ Ω,
                    IsTwistedConjugate ⊤ θ.toMonoidHom (D₀.rep γ j) (ι (eθ v))) ∧
                  (∀ v, t₀ l ^ 2 • v ∈ Ω → (N γ (ι (eθ (t₀ l ^ 2 • v))) ↔
                    ∃! k, v ∈ orbit Hθ (A.term k).x)) ∧
                  ∀ k, let y := D₀.rep γ (idx k)
                       let v := t₀ l ^ 2 • (A.term k).x
                       v ∈ Ω ∧ IsTwistedConjugate ⊤ θ.toMonoidHom y (ι (eθ v)) ∧
                       (A.term k).weight = D₀.factor γ y / ((δ : ℂ) * (c * d) * dilationRadius (t₀ l) ^ Γ.dim)) ∧
              (∀ φ, ∀ᶠ l in atTop, D₀.Matches
                (fun γ => (c * d * q₀ l) • (R l γ).value) (lift l φ) φ) ∧
              ∀ v : T, (i v).charpoly.Separable →
                let covers := fun A : OrbitRow ν T =>
                  (∀ j l, (A.term j).x ∈ orbit Hθ (A.term l).x → j = l) ∧
                  (∀ y, (∃ P : G, i y = P.val * i v * (P⁻¹).val) ↔
                    ∃ j, y ∈ orbit Hθ (A.term j).x) ∧
                  (∀ j, (A.term j).SelfDualMass ψ₀ β eθ (D₁ (A.term j).x) 1)
                (∃ A, covers A ∧ 0 < A.count ∧
                  ∀ j, (A.term j).weight = 1 ∧ IsClosed (orbit Hθ (A.term j).x)) ∧
                ∀ A, covers A →
                  let δ₁ := fun j => Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
                    (detModuloKernel (D₁ (A.term j).x)))
                  (∀ j, 0 < δ₁ j) ∧ ∃ (J₁ : O → Fin A.count) (a : O → ℝ≥0),
                    let Γ' : CharacterGerm.{0,0,0,0} Unit T O :=
                      { Γ with regular := fun r => (a r : ℂ) • Γ.regular r }
                    (∀ r, a r ≠ 0) ∧ a r₀ = 1 ∧
                    Γ'.InvariantFiber (G := Hθ) ξ ∧
                    (∀ s : Fˣ, ‖(s : F)‖ < 1 → ∀ r j, (N₁ r).x ∈ closure (Set.range
                      (fun p : ℕ × Hθ => (s ^ 2) ^ p.1 • (p.2⁻¹ • (A.term j).x))) ↔ j = J₁ r) ∧
                    ∀ (w : Fin A.count → ℂ) (t : Fˣ), ‖(t : F)‖ < 1 →
                      let A₁ := A.withWeights (fun j => w j * (δ₁ j : ℂ))
                      A₁.RegularSlices Γ' t (w ∘ J₁) ∧
                      ∀ {J : Type p} [Fintype J] (M : GermModel.{h,j,z,p,k} ψ₀ X.μ X.Q.characters J)
                        [ContinuousSMul X.G M.Y] [SMulCommClass X.G F M.Y]
                        {b' : ℕ} (f : M.Y → Fin b' → F) (U : ℕ → SchwartzBruhat M.Y → SchwartzBruhat X.G)
                        (SO : I → Distribution X.G) (R' : ℕ → I → OrbitRow X.μ M.Y),
                        M.OrbitFiber f → M.Scaled t₀ U →
                        (B.C.kind (B.P x).group = .evenO → ∃ τ : Module.End ℂ (SchwartzBruhat M.Y),
                          OuterCompatible (M.expansion t₀ U) H.c τ) →
                        (∀ (φ : SchwartzBruhat G) h, D₀.Matches SO φ h → (tablePrincipalTests B D x α H.β).Matches φ h) →
                        (∀ y, ∀ᶠ n in atTop, ∀ i, SO i (H.projection (U n y)) = q₀ n * (R' n i).value y) →
                        ∀ {K' : Type g₁} [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K']
                          [LocallyCompactSpace K'] [SecondCountableTopology K'] [MeasurableSpace K'] [BorelSpace K']
                          {η : Measure K'} [η.IsHaarMeasure] [η.IsMulRightInvariant]
                          {Z : Type z₁} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
                          [CompactOpenExhaustion Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction K' Z]
                          [ContinuousSMul K' Z] [T2Space Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
                          (dZ : Measure Z) [dZ.IsAddHaarMeasure] {eZ : Z → Z → ℂ} (hZ : IsSelfDualBicharacter eZ)
                        {R₁ : Type i₁} {R₂ : Type i₂} (A' : R₁ → OrbitRow ν T) (B₁ : R₁ → OrbitRow η Z)
                        (B₂ : R₂ → OrbitRow η Z) (C : R₂ → OrbitRow X.μ M.Y)
                        (γ : ℂ) (r₁ : R₁) (s₀ : R₂),
                        letI := IsModuleTopology.isTopologicalAddGroup F M.Y
                        ‖γ‖ = 1 → (∀ r, ‖w (J₁ r)‖ = 1) → ‖dilationRadius t‖ < 1 →
                        CosetVolumes A' B₁ → CosetIntegrals A' B₁ dT.measure
                          (isSelfDualBicharacter_pairingCharacter ψ₀ hs hn) dZ hZ γ →
                        CosetVolumes B₂ C → CosetIntegrals B₂ C dZ hZ M.dY.measure
                          (isSelfDualBicharacter_pairingCharacter ψ₀ M.symm M.nondeg) 1 →
                        A' r₁ = A₁ → (C s₀).RegularSlices M.D t (fun _ => 1) →
                        (∀ᶠ n in atTop, ∃ (r : R₁) (s : R₂) (a b : ℂ),
                          A₁.ray Γ.dim t n = a • (A' r).value ∧ a • (B₁ r).value = b • (B₂ s).value ∧
                          (C s₀).ray M.D.dim t n = b • (C s).value) →
                        (∀ᶠ n in atTop, ∀ i, ∃ (m o : ℕ) (j : Fin m → R₁) (l : Fin o → R₂)
                          (a : Fin m → ℂ) (b : Fin o → ℂ),
                          RowChecks (Sum.elim (fun _ : Unit => R n i) (A' ∘ j)) (Sum.elim (fun _ => 1) (-a)) ∧
                          RowChecks (Sum.elim (B₁ ∘ j) (B₂ ∘ l)) (Sum.elim a (-b)) ∧
                          RowChecks (Sum.elim (fun _ : Unit => R' n i) (C ∘ l)) (Sum.elim (fun _ => 1) (-b))) →
                      ∀ {E' : Type h₁} [Group E'] [MulAction E' J] [MulAction.IsPretransitive E' J]
                        (ad : E' → X.G ≃ₜ* X.G) (lin : E' → M.Y ≃L[F] M.Y) (N' : J → OrbitTerm X.μ M.Y),
                        (∀ r, (N' r).x = M.x r) → (∀ r, M.D.regular r = (N' r).integral) →
                        (∀ a, ∀ᶠ g in 𝓝 (1 : X.G), lin a (M.e.symm g) = M.e.symm (ad a g)) →
                        (∀ a x y, M.β (lin a x) (lin a y) = M.β x y) →
                        (∀ a (g : X.G) x, lin a (g • x) = ad a g • lin a x) →
                        (∀ a r, ∃ h : X.G, lin a (M.x r) = h⁻¹ • M.x (a • r) ∧
                          OrbitTransport (N' r) (N' (a • r)) (ad a) h) →
                        (∀ a j, RowTransport (C j) (C j) (ad a) (lin a) 1) →
                        ∀ j₀, WhittakerLattices.{h,0,0,q} X.μ w'.U w'.χ ψ₀ M.symm M.nondeg M.dY M.e
                          (M.x j₀) (M.D.regular j₀) M.D.dim →
                        PrincipalCalibration.{u,v,w,i,0,r,o,j,b,h,z,e,a,0,p,k,y,0,q} B D x X w'

end Langlands.Endoscopy.Generic
