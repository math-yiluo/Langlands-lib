import Langlands.Endoscopy.Generic.ClassicalStep
import Langlands.Endoscopy.Generic.SingletonApplication

/-! # Induction over the two individual standard dimensions -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Packet ECR ECR.Parabolic Whittaker Tempered

universe u v w i g r o j b h z e a m p k l t q y

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- Principal twisted comparison data at a singleton. The matching
character identity ECR1 is imposed separately. -/
def ClassicalPacket.PrincipalInput
    {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G) (L : Principal.{u,v,w,i,g,r,t,a} S P) : Prop :=
  ∃ (p₀ : ℕ) (_ : Fact p₀.Prime) (E : PadicField.{q} p₀),
    letI := E.canonicalNormedField
    letI := E.canonicalValuativeRel
    letI : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
    ∃ (_ : Algebra F E.Carrier) (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
      (ψ : UnitaryAdditiveCharacter E.Carrier) (_ : ∀ x, ψ.complex (σ x) = ψ.complex x)
      (n : ℕ) (_ : n + 1 = C.dimension P.blocks),
      let G := GeneralLinear (n + 1) E.Carrier
      letI : MeasurableSpace G := _root_.borel G
      letI : BorelSpace G := ⟨rfl⟩
      ∃ (ν : Measure G) (_ : ν.IsHaarMeasure) (ρ : SmoothRep.{0,q,max q y} ℂ G)
        (hadm : IsAdmissible ρ.representation) (_ : ρ.representation.IsIrreducible)
        (_ : E.canonicalTopologicalData.IsTempered ρ.representation)
        (W : TwistedExtension (glTwist σ (n + 1) hσ) ρ.representation)
        (R : PrincipalTests L G X.G)
        (V Y : Type) (_ : TopologicalSpace V) (_ : TopologicalSpace Y)
        (O : Type m) (_ : Fintype O) (J : Type p) (_ : Fintype J)
        (A : RegularChart G V O) (B : Expansion.{h,j,0,p,k} X.G X.Q.I Y J)
        (c : O → ℂ) (d : ℝ) (z₀ : ℂ) (a₀ : O → ℂ) (r₀ : O) (j₀ : J),
        let D := BaseChange.twistedDistribution ν ρ.representation hadm W.op.toLinearMap
        let B₀ : RegularChart X.G Y J :=
          ⟨B.chart, fun j => (B.regular j).comp B.fourier⟩
        (∀ f h, R.Matches f h → (X.labels w').Reads (R.connected h) (X.θ h)) ∧
        (∀ f, L.extendedTheta (R.twist f) = D f) ∧
        A.HasLimit D c ∧ Expands X.μ X.Q.characters B ∧
        LinearIndependent ℂ A.regular ∧ LinearIndependent ℂ B₀.regular ∧
        B₀.AdjointTests R.Matches ∧ A.Transfers B₀ R.Matches d z₀ a₀ ∧
        (UnitWhittakerAction (glFunctionals ψ n ρ.representation) W → ‖c r₀‖ = d) ∧
        ∀ i, B.coeff i j₀ = indicator (Nontrivial (functionals w'.U w'.χ (X.Q.π i)))

/-- Nonarchimedean classical induction for a collection closed under the
indicated proper factorizations, with explicit local comparison inputs. -/
def ClassicalInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    (family : ∀ P : ECR.Parameter.{u,v,w,i} C,
      Set (ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)),
    TwistDimensions C →
    (∀ P, TemperedBlocks P → ∀ X ∈ family P, Fintype.card X.Q.I = 1 →
      ∀ w', Subsingleton X.G ∨ ∃ L : Principal.{u,v,w,i,g,r,t,a} S P,
        ClassicalPacket.PrincipalInput.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,t,q,y} X w' L ∧
          ECR1Statement (X.full w') L) →
    (∀ P, TemperedBlocks P → ∀ X ∈ family P, 1 < Fintype.card X.Q.I →
      ∀ (w' : WhittakerDatum F X.G) (s : A P.I), ConnectedSign P s →
      P.family.centralRelations.mkQ s ≠ 0 →
      ∃ D : ClassicalPacket.Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s,
        Nonempty (ClassicalPacket.Comparison.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l} X w' D) ∧
        (∀ n, TensorRelation (X.full w') D.datum n) ∧
        D.pos ∈ family D.split.pos.param ∧ D.neg ∈ family D.split.neg.param) →
    ∀ P, TemperedBlocks P → ∀ X ∈ family P, ∀ w', X.GenericAt w'

end Langlands.Endoscopy.Generic
