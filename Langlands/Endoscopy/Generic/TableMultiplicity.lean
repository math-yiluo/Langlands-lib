import Langlands.Endoscopy.Generic.PrincipalReads
import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Generic.OuterExpansion
import Langlands.Endoscopy.Generic.TwistedNorm

/-! # Whittaker multiplicity at a tempered table entry -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket
open scoped _root_.Topology Classical

universe u v w i g r o j b h z e a m p k y l q

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- Apply the principal comparison at any finite packet size, on the connected
packet at the specified Whittaker datum. -/
def TableMultiplicityStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G) (H : TableChart B X w')
    (occ : (X.full w').Occ ≃ (B.packet x).Occ),
    B.Presents x → x.G.Tempered x.ψ → D.ECR1 x →
    (∀ d, (X.full w').label d = (B.packet x).label (occ d)) →
  ∀ (p₀ : ℕ) [Fact p₀.Prime] (E : PadicField.{g} p₀),
    letI := E.canonicalNormedField
    letI := E.canonicalValuativeRel
    letI : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
    ∀ [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
      (ψ : UnitaryAdditiveCharacter E.Carrier) (n : ℕ),
      let G := GeneralLinear (n + 1) E.Carrier
      letI : MeasurableSpace G := _root_.borel G
      letI : BorelSpace G := ⟨rfl⟩
      let θ := glTwist σ (n + 1) hσ
      ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
        (α : G ≃ₜ* (D.gl x).glGroup.X)
        {Vρ : Type y} [AddCommGroup Vρ] [Module ℂ Vρ]
        (ρ : Representation ℂ G Vρ) (ha : IsAdmissible ρ)
        (aρ : ρ.Equiv
          (((D.gl x).glGroup.model (D.gl x).rep).representation.comp α.toMonoidHom))
        (ℓ : glFunctionals ψ n ρ),
        μ.map α = (D.gl x).glGroup.haar → (∀ z, α (θ z) = (D.gl x).twist (α z)) →
        ρ.IsIrreducible →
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
        (∀ L : TwistedExtension θ ρ,
          (∀ v, aρ (L.op v) = (D.gl x).extension (aρ v)) →
          TwistedGerm A T S (BaseChange.twistedDistribution μ ρ ha L.op.toLinearMap)) →
        CompactType.Approximates C (GeneralLinear.upperUnipotent (n + 1) E.Carrier) (standardCharacter ψ n) →
        CompactType.Stable C → (∀ᶠ n in atTop, (C n).Invariant θ) →
        0 < d → IsolatesCompact A T S θ C r₀ d → LinearIndependent ℂ A₀.regular →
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
        GermModel.AtOrbit.{h,j,z,p,k,q} M j₀ w'.U w'.χ ∧
        (∀ i, M.D.coeff i j₀ = indicator (Nontrivial (functionals w'.U w'.χ (X.Q.π i)))) ∧
        ∃! i, Nontrivial (functionals w'.U w'.χ (X.Q.π i))

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.TableMultiplicityStatement
