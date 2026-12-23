import Langlands.Endoscopy.Generic.TableMultiplicity
import Langlands.Endoscopy.Generic.ProductMultiplicity

/-! # Principal comparison data at a table key -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket
open scoped _root_.Topology Classical

universe u v w i g r o j b h z e a m p k y l q

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p₀ : ℕ} [Fact p₀.Prime] {E : PadicField.{g} p₀}
local instance principalCalibrationNontriviallyNormedField : NontriviallyNormedField E.Carrier := E.canonicalNormedField
local instance principalCalibrationValuativeRel : ValuativeRel E.Carrier := E.canonicalValuativeRel
local instance principalCalibrationIsNonarchimedeanLocalField : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
local instance principalCalibrationMeasurableSpace (n : ℕ) : MeasurableSpace (GeneralLinear n E.Carrier) := _root_.borel _
local instance principalCalibrationBorelSpace (n : ℕ) : BorelSpace (GeneralLinear n E.Carrier) := ⟨rfl⟩

/-- The local data for the principal identity, including the degree-zero case.
There is no condition on the number of generic members. -/
inductive PrincipalCalibration {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G) : Prop where
  | trivial (small : Subsingleton X.G) (single : Fintype.card X.Q.I = 1)
  | gl (H : TableChart B X w') (occ : (X.full w').Occ ≃ (B.packet x).Occ)
      (labels : ∀ d, (X.full w').label d = (B.packet x).label (occ d))
      (p₀ : ℕ) [Fact p₀.Prime] (E : PadicField.{g} p₀) [Algebra F E.Carrier]
      (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
      (ψ : UnitaryAdditiveCharacter E.Carrier) (n : ℕ)
      (μ : Measure (GeneralLinear (n + 1) E.Carrier)) [μ.IsHaarMeasure] [μ.Regular]
      (α : GeneralLinear (n + 1) E.Carrier ≃ₜ* (D.gl x).glGroup.X)
      {Vρ : Type y} [AddCommGroup Vρ] [Module ℂ Vρ]
      (ρ : Representation ℂ (GeneralLinear (n + 1) E.Carrier) Vρ) (ha : IsAdmissible ρ)
      (aρ : ρ.Equiv (((D.gl x).glGroup.model (D.gl x).rep).representation.comp α.toMonoidHom))
      (ℓ : glFunctionals ψ n ρ)
      (C : ℕ → CompactType μ) (ψ₀ : UnitaryAdditiveCharacter F)
      {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
      {bV : LinearMap.BilinForm F V} (hs : bV.IsSymm) (hn : bV.Nondegenerate)
      (dV : AdditiveHaarMeasure V) {O : Type m} [Fintype O]
      (A : CharacterGerm.{0,0,m,l} Unit V O)
      (S : SchwartzBruhat V → SchwartzBruhat (GeneralLinear (n + 1) E.Carrier))
      (t₀ : ℕ → Fˣ) (r₀ : O) (d : ℝ)
      {J : Type p} [Fintype J] (M : GermModel.{h,j,z,p,k} ψ₀ X.μ X.Q.characters J)
      [ContinuousSMul X.G M.Y] {b' : ℕ} (f : M.Y → Fin b' → F)
      (U : ℕ → SchwartzBruhat M.Y → SchwartzBruhat X.G)
      (c : ℂ) (Δ : O → ℂ) (j₀ : J)
      (measure : μ.map α = (D.gl x).glGroup.haar)
      (twist : ∀ z, α (glTwist σ (n + 1) hσ z) = (D.gl x).twist (α z))
      (irr : ρ.IsIrreducible) (nz : ℓ.val ≠ 0)
      (fixed : ∀ v, ℓ.val (aρ.symm ((D.gl x).extension (aρ v))) = ℓ.val v)
      (limit : Tendsto (fun n => (t₀ n : F)) atTop (𝓝 0))
      (regular : ∀ r, SquareHomogeneous F (A.regular r) A.dim)
      (lower : ∀ j, SquareHomogeneous F (A.lower j) (A.lowerDim j))
      (germ : ∀ L : TwistedExtension (glTwist σ (n + 1) hσ) ρ,
        (∀ v, aρ (L.op v) = (D.gl x).extension (aρ v)) →
        TwistedGerm A (pairingFourierSB ψ₀ hs hn dV) S
          (BaseChange.twistedDistribution μ ρ ha L.op.toLinearMap))
      (approx : CompactType.Approximates C (GeneralLinear.upperUnipotent (n + 1) E.Carrier)
        (standardCharacter ψ n))
      (stable : CompactType.Stable C) (inv : ∀ᶠ i in atTop, (C i).Invariant (glTwist σ (n + 1) hσ))
      (pos : 0 < d)
      (isolate : IsolatesCompact A (pairingFourierSB ψ₀ hs hn dV) S (glTwist σ (n + 1) hσ) C r₀ d)
      (indep : LinearIndependent ℂ (fun r => (A.regular r).comp (pairingFourierSB ψ₀ hs hn dV)))
      (fibre : M.OrbitFiber f) (orb : M.Orbital) (scaled : M.Scaled t₀ U)
      (outer : B.C.kind (B.P x).group = .evenO → ∃ τ : Module.End ℂ (SchwartzBruhat M.Y),
        OuterCompatible (M.expansion t₀ U) H.c τ)
      (transfer :
        let R := (tablePrincipalTests B D x α H.β).projected H.projection
        let A₀ : RegularChart (GeneralLinear (n + 1) E.Carrier) V O :=
          ⟨fun n φ => S (regularDilation A.dim (t₀ n) φ),
            fun r => (A.regular r).comp (pairingFourierSB ψ₀ hs hn dV)⟩
        let M₀ : RegularChart X.G M.Y J :=
          ⟨U, fun j => (M.D.regular j).comp (pairingFourierSB ψ₀ M.symm M.nondeg M.dY)⟩
        (M₀.projected H.projection).AdjointTests R.Matches ∧
        A₀.Transfers (M₀.projected H.projection) R.Matches d c Δ)
      (lattice : WhittakerLattices.{h,0,0,q} X.μ w'.U w'.χ ψ₀ M.symm M.nondeg M.dY M.e
        (M.x j₀) (M.D.regular j₀) M.D.dim)

/-- Uniform form of the principal calculation, allowing trivial factors. -/
def PrincipalCalibrationStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G), B.Presents x → x.G.Tempered x.ψ → D.ECR1 x →
    PrincipalCalibration.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q} B D x X w' →
    UnitMultiplicity w'.U w'.χ X.Q.π

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.PrincipalCalibrationStatement
