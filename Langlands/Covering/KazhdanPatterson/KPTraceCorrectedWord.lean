import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedUnit

/-! # Hecke words with corrected local coordinates -/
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

/-- The coordinate used in each letter after moving the local level. -/
def correctedCoordinate (e : (σ).Extension ≃* (σ).Extension) : (σ).Extension ≃* B :=
  (J).trans (C.localCoverChange v e)

theorem correctedCoordinate_eq (e : (σ).Extension ≃* (σ).Extension) :
    ⇑(C.correctedCoordinate v e) = C.localCoverChange v e ∘ J :=
  rfl

theorem correctedCoordinate_apply (e : (σ).Extension ≃* (σ).Extension) (x : (σ).Extension) :
    C.correctedCoordinate v e x = J (e x) := by
  rw [C.correctedCoordinate_eq, Function.comp_apply, C.localCoverChange_apply]

theorem matching_of_corrected {e : (σ).Extension ≃* (σ).Extension} (he : PreservesPowerCoordinates σ e)
    {f : G → ℂ} {u : B → ℂ} (hm : kpTraceFiniteMatch C v f (u ∘ C.localCoverChange v e)) :
    kpTraceFiniteMatch C v f u := by
  intro y hy
  let κ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
  let s := kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) κ H c y
  have hs : projection σ s = y ^ n := projection_kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) κ H c y
  have hf : (u ∘ J) ∘ e = (u ∘ C.localCoverChange v e) ∘ J :=
    funext fun x => congrArg u (C.localCoverChange_apply v e x).symm
  apply he.matching (u := u ∘ J) hs
  rw [hf]
  exact hm y hy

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

/-- Spherical transfer for a corrected outside coordinate, with the orbital
identity in the original coordinates. -/
theorem correctedWordMatch {e : (σ).Extension ≃* (σ).Extension} (he : PreservesPowerCoordinates σ e)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    [TopologicalSpace (σ).Extension] [IsTopologicalGroup (σ).Extension] [T2Space (σ).Extension]
    [MeasurableSpace (σ).Extension] [BorelSpace (σ).Extension]
    (ν : Measure (σ).Extension) [ν.IsHaarMeasure] (V : OpenSubgroup (σ).Extension)
    (hV : IsCompact (V : Set (σ).Extension)) (hLV : V.toSubgroup = (D).lift.range)
    {ϖ : (F)ˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    {f : G → ℂ} {u : B → ℂ}
    (hpair : C.SphericalPair v hv f (u ∘ C.localCoverChange v e)) (l : List L) :
    kpTraceFiniteMatch C v
      (kpTraceInsertWord («X» := fun _ : L => X) (fun _ => μ) (fun _ => kpTraceLinearCoordinate v)
        (fun z => kpTraceCornerLetter (standardHeckeElement E r z.1) z.2) l f)
      (kpTraceInsertWord («X» := fun _ : L => (σ).Extension) (fun _ => ν) (fun _ => ⇑(C.correctedCoordinate v e))
        (fun z => kpTraceCornerLetter (kpCoverStandardTest σ ν V hV ϖ z.1) z.2) l u) := by
  obtain ⟨χ,η,hε,hunr,hp,hf,hu⟩ := hpair
  apply C.matching_of_corrected v he
  rw [C.correctedCoordinate_eq v e]
  have hid := kpTraceInsertWord.comp_hom («X» := fun _ : L => (σ).Extension)
    (fun _ => ν) (C.localCoverChange v e).toMonoidHom (fun _ => ⇑J)
    (fun z => kpTraceCornerLetter (kpCoverStandardTest σ ν V hV ϖ z.1) z.2) l u
  simp only [MulEquiv.coe_toMonoidHom] at hid
  rw [hid]
  exact C.tameWordMatch v hv χ η hε hunr hp ho hr ν V hV hLV hϖ hf hu l

end Langlands.KazhdanPatterson.KPTraceCoverData
