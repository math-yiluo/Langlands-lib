import Langlands.Endoscopy.Generic.Singleton
import Langlands.Endoscopy.Generic.Conjecture
import Langlands.Endoscopy.Generic.Connected
import Langlands.Endoscopy.Tempered.RegularCoefficientStatement

/-! # The finite singleton case for a fixed Whittaker datum -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory ECR Whittaker Tempered
open scoped Classical

universe u v w i g r o t a h x y k j b m l e z s ee kk

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- Principal transfer for the connected packet given by restriction, with its
ordinary local expansion and the trace pairing for the specified datum. -/
def SingletonApplicationStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (w₀ : WhittakerDatum F H) {φ : FiniteParameter F}
    {S : Type s} [Group S] [Fintype S] {Cφ : φ.Components S}
    (Q : SmoothPacket.{0,h,m,s,l,ee} w₀ Cφ)
    {C : Catalog.{u,v,w}} {S₀ : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S₀ P) (L : Principal.{u,v,w,i,g,r,t,a} S₀ P)
    {B : Type b} [AddCommGroup B] (q : B →+ P.family.Full) (e₀ : Multiplicative B ≃* S)
    (η : Q.I → AddChar B ℂ) (res : packet.Occ → Q.I)
    (p : ℕ) [Fact p.Prime] (E : PadicField.{e} p),
    letI := E.canonicalNormedField
    letI := E.canonicalValuativeRel
    letI : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
    ∀ [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
      (ψ : UnitaryAdditiveCharacter E.Carrier) (_hψ : ∀ x, ψ.complex (σ x) = ψ.complex x)
      (n : ℕ),
      let G := GeneralLinear (n + 1) E.Carrier
      letI : MeasurableSpace G := borel G
      letI : BorelSpace G := ⟨rfl⟩
      ∀ (ν : Measure G) [ν.IsHaarMeasure] (ρ : SmoothRep.{0,e,max e z} ℂ G)
        (hadm : IsAdmissible ρ.representation) (_hirr : ρ.representation.IsIrreducible)
        (_ht : E.canonicalTopologicalData.IsTempered ρ.representation)
        (W : TwistedExtension (glTwist σ (n + 1) hσ) ρ.representation)
        (R : PrincipalTests L G H)
        {X : Type x} {Y : Type y} [TopologicalSpace X] [TopologicalSpace Y]
        {O : Type k} [Fintype O] {J : Type j} [Fintype J]
        (A : RegularChart G X O) (A' : Expansion.{h,m,y,j,kk} H Q.I Y J)
        (c : O → ℂ) (d : ℝ) (z : ℂ) (a : O → ℂ) (r₀ : O) (j₀ : J),
        let D := BaseChange.twistedDistribution ν ρ.representation hadm W.op.toLinearMap
        let T := fun i => Character.distribution μ (Q.π i) (Q.adm i)
        let A₀ : RegularChart H Y J :=
          ⟨A'.chart, fun j => (A'.regular j).comp A'.fourier⟩
        Fintype.card Q.I = 1 → (Function.Surjective η ∨ Function.Surjective packet.pairing) →
        (∀ i b, Q.pairing.value i (e₀ (Multiplicative.ofAdd b)) = η i b) →
        PresentsConnected P q → P.sArthur = 0 →
        (∀ i b, packet.pairing i (q b) = η (res i) b) →
        (∀ f h, R.Matches f h → RestrictsAt packet res (R.connected h) (fun i => T i h)) →
        ECR1Statement packet L → (∀ f, L.extendedTheta (R.twist f) = D f) →
        A.HasLimit D c → Expands μ ⟨Q.V, Q.π, Q.adm, Q.irr⟩ A' →
        LinearIndependent ℂ A.regular → LinearIndependent ℂ A₀.regular →
        A₀.AdjointTests R.Matches → A.Transfers A₀ R.Matches d z a →
        (UnitWhittakerAction (glFunctionals ψ n ρ.representation) W → ‖c r₀‖ = d) →
        (∀ i, A'.coeff i j₀ = if Nontrivial (functionals w₀.U w₀.χ (Q.π i)) then 1 else 0) →
        SmoothConjecture w₀ Q

end Langlands.Endoscopy.Generic
