import Langlands.Covering.KazhdanPatterson.KPTraceCartanLetter
import Langlands.Covering.KazhdanPatterson.KPTraceStandardCoordinate
import Langlands.Covering.KazhdanPatterson.KPTraceTameUnitMatch
import Langlands.Covering.KazhdanPatterson.KPSphericalHeckeTransferProof
import Langlands.Covering.KazhdanPatterson.KPSphericalOrbitalTransferStatement

/-! # Orbital matching of spherical words at a tame finite place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory GeneralLinear KTheory NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl projection)
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open Global Automorphic CompletionPadic Correspondence Unramified
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "I" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "J" => C.traceLocalEquiv v
local notation "D" => C.tameSplit v hv
local notation "B" => (C.datum.localCocycle (.inl v)).Extension
local notation "Z" => (Subgroup.center (σ).Extension).subtype
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "A" => kpFinitePlace_rootsOfUnity_pow (n := n) v

/-- A transfer gives matching in the local coordinates of the adelic extension
whenever its spherical image pulls back from the given covering test. -/
def MatchesSpherical (χ : Fˣ →* ℂˣ) (T : (G → ℂ) →ₗ[ℂ] ((σ).Extension → ℂ)) : Prop :=
  ∀ f u, IsSphericalHeckeFunction I scalar χ f → T f = u ∘ J → kpTraceFiniteMatch C v f u

theorem exists_matchingTransfer (χ : Fˣ →* ℂˣ) (η : Subgroup.center (σ).Extension →* ℂˣ)
    (hε : ∀ a, η ⟨inl σ a, (σ).inl_mem_center a⟩ = (ε).val a)
    (hunr : ∀ z : Subgroup.center (σ).Extension, z.val ∈ (D).lift.range → η z = 1)
    (hp : ∀ z : Fˣ, η ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n A z⟩ = χ z)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) :
    ∃ T, kpTraceCartanTransfer D χ η T ∧
      (∀ f, IsSphericalHeckeFunction I scalar χ f → IsSphericalHeckeFunction (D).lift.range Z η (T f)) ∧
      (∀ f, IsSphericalHeckeFunction I scalar χ f → ∀ g, IsSphericalHeckeFunction I scalar χ g →
        T (sphericalConvolution I scalar f g) = sphericalConvolution (D).lift.range Z (T f) (T g)) ∧
      C.MatchesSpherical v χ T := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hdef := WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff
  have hn := kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv
  have hroot := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  have hD := C.tameSplit_normalized v hv
  obtain ⟨hl, ht, _, _, T, hb, hbij, hm⟩ := kpSphericalHeckeTransfer F n hroot
    (kpFinitePlace_natCast_ne_zero v) hn A H (Or.inr rfl) (r+1) c (C.hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v C.ρ) hdef D hD ε η χ hε hunr hp
  refine ⟨T, ?_, fun _ h => hbij.1 h, hm, ?_⟩
  · intro a ha
    obtain ⟨f, hf⟩ := hl a
    obtain ⟨u, hu⟩ := ht a
    exact ⟨f, hf, (hb a f u (fun _ _ hij => ha hij) hf hu).symm ▸ hu⟩
  · intro f u hf he
    have h := ho F n hroot (kpFinitePlace_natCast_ne_zero v) hn A H (Or.inr rfl) (r+1) hr c
      (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ) hdef D hD ε η χ hε hunr hp T hb f hf
    erw [he] at h
    exact h

open KPSphericalCuspidalFamily
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
local notation "E" => padicField v
local notation "X" => FiniteLocalGL K (r+1) v
local notation "L" => Fin (r+2) × Bool
local notation "μ" => sphericalHaar E r
local notation "U" => sphericalOpenSubgroup E r
local notation "hc" => sphericalOpenSubgroup_isCompact E r
private local instance (r : ℕ) : T2Space (FiniteLocalGL K (r+1) v) :=
  (E).canonicalTopologicalData.generalLinearT2Space (r+1)
private local instance (r : ℕ) : (sphericalHaar E r).IsHaarMeasure := sphericalHaar_isHaar E r

/-- Starting from normalized spherical units, the standard insertions with
adjoints satisfy local matching for every word. -/
theorem tameWordMatch (χ : Fˣ →* ℂˣ) (η : Subgroup.center (σ).Extension →* ℂˣ)
    (hε : ∀ a, η ⟨inl σ a, (σ).inl_mem_center a⟩ = (ε).val a)
    (hunr : ∀ z : Subgroup.center (σ).Extension, z.val ∈ (D).lift.range → η z = 1)
    (hp : ∀ z : Fˣ, η ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n A z⟩ = χ z)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    [TopologicalSpace (σ).Extension] [IsTopologicalGroup (σ).Extension] [T2Space (σ).Extension]
    [MeasurableSpace (σ).Extension] [BorelSpace (σ).Extension]
    (ν : Measure (σ).Extension) [ν.IsHaarMeasure] (V : OpenSubgroup (σ).Extension)
    (hV : IsCompact (V : Set (σ).Extension)) (hLV : V.toSubgroup = (D).lift.range)
    {ϖ : (F)ˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    {f : G → ℂ} {u : B → ℂ}
    (hf : IsSphericalCosetFunction I scalar χ 1 1 f)
    (hu : IsSphericalCosetFunction (D).lift.range Z η 1 1 (u ∘ J)) (l : List L) :
    kpTraceFiniteMatch C v
      (kpTraceInsertWord («X» := fun _ : L => X) (fun _ => μ) (fun _ => kpTraceLinearCoordinate v)
        (fun z => kpTraceCornerLetter (standardHeckeElement E r z.1) z.2) l f)
      (kpTraceInsertWord («X» := fun _ : L => (σ).Extension) (fun _ => ν) (fun _ => ⇑J)
        (fun z => kpTraceCornerLetter (kpCoverStandardTest σ ν V hV ϖ z.1) z.2) l u) := by
  obtain ⟨T,hT,ht,hm,hmatch⟩ := C.exists_matchingTransfer v hv χ η hε hunr hp ho hr
  have hD := (C.tameSplit_normalized v hv).1
  have hk := kpTraceCentralKernel.cover (Nat.succ_pos r) σ D hD ε η hε hunr
  have hd (a b : Fin (r+1) → Fˣ) : (σ) (diagonalUnits a, diagonalUnits b) = torusPairing H c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  let g := kpTraceStandardRepresentative v r ϖ
  let e := kpTraceStandardCoordinate v r
  have hg (i : Fin (r+2)) : e (g i) = diagonalUnits (kpStandardTuple r ϖ i) := e.apply_symm_apply _
  have hw := hT.word μ U hc e (kpTraceStandardCoordinate.level v) ν V hV hLV J hk hD H c A hd
    hϖ g hg ht hm hf hu l
  have he : standardHeckeElement E r = fun i => Hecke.HeckeAlgebra.Corner.doubleCoset U hc μ (g i) :=
    funext (kpTraceStandardCoordinate.standard v hϖ)
  rw [he]
  exact hmatch _ _ hw.1 hw.2

end Langlands.KazhdanPatterson.KPTraceCoverData
