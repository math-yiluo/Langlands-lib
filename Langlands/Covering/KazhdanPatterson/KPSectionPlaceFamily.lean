import Langlands.Covering.KazhdanPatterson.KPSectionPlaceEquiv
import Langlands.Covering.KazhdanPatterson.KPSectionFamilyTransport
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
import Langlands.Covering.KazhdanPatterson.KPTraceTensorAssembly
import Langlands.Covering.KazhdanPatterson.KPTraceOutsideLine

/-! # The two local section families in finite adelic coordinates -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPArchRadial
open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory CharZeroLocalField Unramified Correspondence Hecke.TestFunction
open HarmonicAnalysis HarmonicAnalysis.Distribution _root_.MeasureTheory Filter _root_.Topology
open scoped Classical
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open private map_inl from Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {r n : ℕ}
  [NeZero n] [Fintype (rootsOfUnity n E.Carrier)] {hn : (n : E.Carrier) ≠ 0}
  {κ : CentralTwoCocycle (GeneralLinear (r+1) E.Carrier) (rootsOfUnity n E.Carrier)}
  {H : E.Carrierˣ →* E.Carrierˣ →* rootsOfUnity n E.Carrier} {c : ℤ}
local notation "G" => GeneralLinear (r+1) E.Carrier
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
local notation "J₀" => (singletons (r+1)).leviCongruenceOpenSubgroup E.Carrier
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (hD : IsKPNormalizedIntegralSplitData (κ.pointwiseMul (determinantTwist H c)) D hn)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n E.Carrier)}
  (ϖ : E.Carrierˣ) (b : SphericalDominantExponents r)
variable {K : Type} [Field K] [NumberField K] {hζK : (primitiveRoots n K).Nonempty}
  {C : KPTraceCoverData hζK (r+1) c} {v : Global.FinitePlace K}
  (e : E.Carrier ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (P : KPSectionPlaceEquiv e κ H c ε C)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Gv" => GeneralLinear (r+1) Fv
local notation "T" => kpFinitePlaceTwistedCocycle hζK v c C.hc C.ρ
local notation "B" => C.datum.localCocycle (.inl v)
local notation "iB" => WeilHilbertSymbol.kpTraceTwistedEquiv hζK c C.hc C.ρ C.hJ C.s C.hs v
local notation "l" => sectionLinearFamily E ϖ b
local notation "t" => sectionCoverFamily E κ H c D hD ε ϖ b

/-- The ordinary test in the coordinates of the completion at `v`. -/
def sectionPlaceLinear (x : SectionTestIndex r) : Gv → ℂ :=
  l x ∘ (KazhdanPatterson.generalLinearRingEquiv e).symm

/-- The covering test in the coordinates of the restricted product at `v`. -/
def sectionPlaceCover (x : SectionTestIndex r) : (B).Extension → ℂ :=
  letI := D.topology
  t x ∘ P.Φ.symm ∘ iB

local notation "L" => sectionPlaceLinear E ϖ b e
local notation "U" => sectionPlaceCover E D hD ϖ b e P
variable (he : Continuous e) (he' : Continuous e.symm)

theorem sectionPlaceLinear_eq (x : SectionTestIndex r) :
    L x = (sectionTransport (BaseChange.generalLinearRingEquiv e he he') (l) x : Gv → ℂ) := rfl

variable [CharZero E.Carrier]

theorem sectionPlaceCover_eq (S : LocalSplitData (projection T)) (x : SectionTestIndex r) :
    letI := C.topology
    letI := D.topology
    letI := S.topology
    U x = sectionTransport (P.continuousEquiv he he' D S) (t) x ∘ C.traceLocalHomeomorph v S := by
  funext g
  exact Eq.refl ((t) x (P.Φ.symm ((iB) g)))

include he he' in
theorem sectionPlace_levels :
    letI := C.topology
    (∀ᶠ k in 𝓝 (1 : Gv), ∀ x g, L x (g*k) = L x g) ∧
    (∀ᶠ k in 𝓝 (1 : (B).Extension), ∀ x g, U x (g*k) = U x g) := by
  let := C.topology
  let := D.topology
  obtain ⟨S⟩ := C.exists_twistedSplitting v
  let := S.topology
  let j := (P.continuousEquiv he he' D S).trans (C.traceLocalHomeomorph v S).symm
  exact ⟨sectionTransport_level (BaseChange.generalLinearRingEquiv e he he') (l)
    (sectionLinearFamily_level E ϖ b),sectionTransport_level j (t)
    (sectionCoverFamily_level E κ H c D hD ε ϖ b)⟩

include he he' in
theorem sectionPlace_test (x : SectionTestIndex r) :
    letI := C.topology
    C.LocalTest (.inl v) (L x) (U x) ∧ IsLocallyConstant (L x) ∧ IsLocallyConstant (U x) := by
  let := C.topology
  let := D.topology
  obtain ⟨S⟩ := C.exists_twistedSplitting v
  let := S.topology
  let j := (P.continuousEquiv he he' D S).trans (C.traceLocalHomeomorph v S).symm
  let a := sectionTransport (BaseChange.generalLinearRingEquiv e he he') (l) x
  let d := sectionTransport j (t) x
  refine ⟨⟨a.continuous,a.hasCompactSupport,d.continuous,d.hasCompactSupport,?_⟩,
    a.locallyConstant,d.locallyConstant⟩
  let q := kpFinitePlaceCoefficientEquiv hζK v
  refine sectionTransport_anti j (t) (inl σ) (inl B) ε.val C.ε.val
    (fun b => P.μ.symm (q b)) ?_ ?_ (sectionCoverFamily_anti E κ H c D hD ε ϖ b) x
  · intro y
    apply (C.traceLocalHomeomorph v S).injective
    unfold j
    rw [ContinuousMulEquiv.trans_apply,ContinuousMulEquiv.apply_symm_apply]
    change P.Φ _ = (iB) _
    rw [P.coeff,MulEquiv.apply_symm_apply]
    exact (map_inl C v y).symm
  · intro y
    rw [← P.character,MulEquiv.apply_symm_apply]
    simp only [q,kpFinitePlaceCoefficientCharacter,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]

end Langlands.KazhdanPatterson.KPArchRadial
