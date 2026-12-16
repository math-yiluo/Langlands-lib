import Langlands.Covering.KazhdanPatterson.KPJointStandardDegree
import Langlands.Covering.KazhdanPatterson.KPCompactUnitTransfer
import Langlands.Covering.KazhdanPatterson.KPTraceTameTransfer

/-! # Tame orbital matching for compact Hecke words -/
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
open Conductor
set_option backward.isDefEq.respectTransparency false
local notation "d" => kpTraceDeterminantDegree F (r+1)
local notation "p" => ((d).comp (projection σ)).comp (J).symm.toMonoidHom

private theorem restrictMatch {f : G → ℂ} {u : B → ℂ} (hm : kpTraceFiniteMatch C v f u)
    (a : (F)ˣ ⧸ FML.unitGroup F) :
    kpTraceFiniteMatch C v (kpJointDegreeCut d a f) (kpJointDegreeCut (p) (a ^ n) u) := by
  intro x hx
  have h := (hm x hx).degreeCut (NeZero.ne n) (projection_kpTwistedStarMap _ _ _ _ x) a
  have he : kpJointDegreeCut (p) (a ^ n) u ∘ (J) =
      kpJointDegreeCut ((d).comp (projection σ)) (a ^ n) (u ∘ (J)) := by
    funext y
    exact congrArg (fun t => @ite ℂ (d (projection σ t) = a ^ n) (Classical.propDecidable _)
      (u ((J) y)) 0)
      ((J).symm_apply_apply y)
  change KPHeckeIntegralIdentity σ _ (kpJointDegreeCut (p) (a ^ n) u ∘ (J)) x _
  rw [he]
  exact h

include hv in
private theorem exists_units :
    ∃ (χ : (F)ˣ →* ℂˣ) (η : Subgroup.center (σ).Extension →* ℂˣ) (f : G → ℂ) (u : B → ℂ),
      KPUnramifiedCoefficientExtension σ D (ε).val η ∧
      (∀ z : (F)ˣ, η ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n A z⟩ = χ z) ∧
      IsSphericalCosetFunction I scalar χ 1 1 f ∧
      IsSphericalCosetFunction (D).lift.range Z η 1 1 (u ∘ J) := by
  have hD := C.tameSplit_normalized v hv
  have hσ (a b : Fin (r+1) → (F)ˣ) : (σ) (diagonalUnits a, diagonalUnits b) = torusPairing H c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  obtain ⟨η,hε,hu⟩ := exists_kpUnramifiedCoefficientExtension σ D (ε).val
  let χ := kpScalarPowerCharacter σ A hσ η
  have hχ (a : (F)ˣ) : η ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n A a⟩ = χ a := rfl
  have hz : ∀ z : (F)ˣ, ∀ g : G, Commute (scalar z) g := Matrix.GeneralLinearGroup.scalar_commute
  obtain ⟨f,hf⟩ := sphericalCosetFunction_exists I χ hz 1 1 (by
    intro b hp q hq a he
    simp only [inv_one, one_mul, mul_one] at he
    rw [he] at hp
    apply kpSphericalLinearCharacter_unramified hD A η χ hu hχ
    rw [integralSubgroup_eq_entrywise]
    exact ((I).mul_mem_cancel_right hq).mp hp)
  have hzt : ∀ z : Subgroup.center (σ).Extension, ∀ g, Commute ((Subgroup.center _).subtype z) g :=
    fun z g => (Subgroup.mem_center_iff.mp z.property g).symm
  obtain ⟨u,hu'⟩ := sphericalCosetFunction_exists (D).lift.range η hzt 1 1 (by
    intro b hp q hq a he
    simp only [inv_one, one_mul, mul_one] at he
    rw [he] at hp
    exact hu a (((D).lift.range.mul_mem_cancel_right hq).mp hp))
  refine ⟨χ,η,f,u ∘ (J).symm,⟨hε,hu⟩,hχ,hf,?_⟩
  simpa only [Function.comp_assoc, MulEquiv.symm_comp_self, Function.comp_id] using hu'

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

/-- A local ordinary Hecke word applied to the compact spherical unit. -/
def compactLinearWord (v : Global.FinitePlace K) (r : ℕ) (l : List (Fin (r+2) × Bool)) :
    GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion → ℂ :=
  kpTraceInsertWord («X» := fun _ : Fin (r+2) × Bool => FiniteLocalGL K (r+1) v)
    (fun _ => sphericalHaar (padicField v) r) (fun _ => kpTraceLinearCoordinate v)
    (fun z => kpTraceCornerLetter (standardHeckeElement (padicField v) r z.1) z.2) l kpIntegralUnitFunction

/-- The compact tests match for every ordered word if spherical orbital transfer holds. -/
theorem tameCompactWordMatch (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    [TopologicalSpace (σ).Extension] [IsTopologicalGroup (σ).Extension] [T2Space (σ).Extension]
    [MeasurableSpace (σ).Extension] [BorelSpace (σ).Extension]
    (ν : Measure (σ).Extension) [ν.IsHaarMeasure] (V : OpenSubgroup (σ).Extension)
    (hV : IsCompact (V : Set (σ).Extension)) (hLV : V.toSubgroup = (D).lift.range)
    {ϖ : (F)ˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (l : List L) :
    kpTraceFiniteMatch C v (compactLinearWord v r l)
      (kpTraceInsertWord («X» := fun _ : L => (σ).Extension) (fun _ => ν) (fun _ => ⇑J)
        (fun z => kpTraceCornerLetter (kpCoverStandardTest σ ν V hV ϖ z.1) z.2) l
        (kpCoveredIntegralUnitFunction σ D (ε).val ∘ (J).symm)) := by
  obtain ⟨χ,η,f,u,⟨hε,hunr⟩,hp,hf,hu⟩ := C.exists_units v hv
  have h := C.tameWordMatch v hv χ η hε hunr hp ho hr ν V hV hLV hϖ hf hu l
  have hm := C.restrictMatch v h (l.map (kpJointLetterDegree r ϖ)).prod
  let g := kpTraceStandardRepresentative v r ϖ
  let e := kpTraceStandardCoordinate v r
  have hg (i : Fin (r+2)) : e (g i) = diagonalUnits (kpStandardTuple r ϖ i) := e.apply_symm_apply _
  have he : standardHeckeElement E r = fun i => Hecke.HeckeAlgebra.Corner.doubleCoset U hc μ (g i) :=
    funext (kpTraceStandardCoordinate.standard v hϖ)
  have hD := C.tameSplit_normalized v hv
  have hl := kpJointDegreeCut.standardLinear μ U hc e (kpTraceStandardCoordinate.level v) ϖ g hg l f
  have ht := kpJointDegreeCut.standardCover J ν V hV hLV hD.1 ϖ l u
  rw [kpJointDegreeCut.linearUnit hf] at hl
  rw [kpJointDegreeCut.coverUnit J hD hε hu] at ht
  unfold compactLinearWord
  rw [he] at hm ⊢
  rw [← ht] at hm
  erw [← hl] at hm
  exact hm

end Langlands.KazhdanPatterson.KPTraceCoverData
