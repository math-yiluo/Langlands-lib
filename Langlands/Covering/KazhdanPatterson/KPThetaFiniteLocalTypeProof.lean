import Langlands.Covering.KazhdanPatterson.KPThetaFiniteFactorizationReduction
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteLocalImages
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteSphericalLine
import Langlands.Covering.KazhdanPatterson.KPZeroSizeImage
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction

/-! # Local image types for finite tensor factorization -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear GeneralLinear.Iwasawa NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Filter
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

private theorem exists_eq_smul_of_linearEquiv_complex {V : Type u}
    [AddCommGroup V] [Module ℂ V] (e : V ≃ₗ[ℂ] ℂ) {w : V} (hw : w ≠ 0) (x : V) :
    ∃ a : ℂ, x = a • w := by
  have hw' : e w ≠ 0 := fun h => hw (e.injective (h.trans (map_zero e).symm))
  refine ⟨e x / e w, e.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw']

section

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v : NumberFieldPlace K, TopologicalSpace ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {v : HeightOneSpectrum (𝓞 K)}

set_option hygiene false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "σᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ
set_option hygiene false in
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v ε hε
set_option hygiene false in
local notation "hₙ" => kpFinitePlace_natCast_ne_zero v

variable {Dv : LocalSplitData (projection σᵥ)} {P : KPPrincipalSeriesCharacter σᵥ Dv εᵥ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000 in
private theorem kpFinitePlaceImageLine_of_zero (hr : r = 0)
    {g : (σᵥ).Extension} {hg : projection σᵥ g = GeneralLinear.permutation r Fᵥ Fin.revPerm}
    {I : KPPrincipalSeriesIntertwiner (F := Fᵥ) (r := r) (n := n) (σ := σᵥ)
      (D := Dv) (ε := εᵥ) hₙ P (P.weylTwist hg)}
    (hreal : IsKPFinitePlaceExceptionalRealization hζ c hc ρ hJ s hs ε hε ω v Dv P g hg I) :
    Nonempty (KPFinitePlaceImageSpace hζ c hc ρ v
      (Dv := Dv) (ε := εᵥ) (P := P) (Q := P.weylTwist hg) I ≃ₗ[ℂ] ℂ) := by
  subst r
  let := Dv.topology
  delta IsKPFinitePlaceExceptionalRealization at hreal
  have hex := hreal.2.2
  with_reducible_and_instances
    have hline := kpZeroSizeImageIsLine (F := Fᵥ) (σ := σᵥ) (D := Dv) (ε := εᵥ)
      hₙ (P := P) (g := g) (hg := hg) (I := I) (μ := hex.choose) hex.choose_spec.1 hex.choose_spec.2
  dsimp (config := { instances := true }) only [KPZeroSizeImageIsLine, KPFinitePlaceImageSpace,
    SmoothRep.instAddCommGroupVObjRepSmoothRepProperty, SmoothRep.instModuleVObjRepSmoothRepProperty,
    instAddCommGroupKPFinitePlaceImageSpace, instModuleComplexKPFinitePlaceImageSpace] at hline ⊢
  with_reducible_and_instances exact hline

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000 in
private theorem kpThetaFiniteLocalTypeProperties_of_pos (hr : 0 < r)
    (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹) :
    KPThetaFiniteLocalTypeProperties hζ c hc ρ hJ s hs ε hε := by
  unfold KPThetaFiniteLocalTypeProperties
  intro ω hω D P g hg I hI
  with_reducible_and_instances
    have htype (v : HeightOneSpectrum (𝓞 K)) : KPFinitePlaceImageType
        hζ c hc ρ (J := J) hJ s hs ε hε (v := v) (Dv := D v) (P := P v)
        (Q := (P v).weylTwist (hg v)) (I v) := by
      exact kpFinitePlaceImageType_of_pos hζ c hc ρ hJ s hs ε hε hcoeff hr (ω := ω) hω
        (v := v) (Dv := D v) (P := P v) (g := g v) (hg := hg v) (I := I v) (hI v)
  delta KPFinitePlaceImageType at htype
  refine ⟨?_, ?_, ?_⟩
  · intro v
    with_reducible_and_instances exact (htype v).2.1
  · intro v f
    with_reducible_and_instances exact ((htype v).2.2 f).exists
  with_reducible_and_instances
    have hfixed := eventually_kpFinitePlaceImageFixedLine hζ c hc ρ (J := J) hJ s hs hcoeff hr
  refine hfixed.mono fun v hv => ?_
  with_reducible_and_instances
    have hv' := hv (D v) (kpFinitePlaceCoefficientCharacter hζ v ε hε) (P v)
      ((P v).weylTwist (hg v)) (I v)
  dsimp only at hv' ⊢
  exact hv'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000 in
private theorem kpThetaFiniteLocalTypeProperties_of_zero (hr : r = 0) :
    KPThetaFiniteLocalTypeProperties hζ c hc ρ hJ s hs ε hε := by
  unfold KPThetaFiniteLocalTypeProperties
  intro ω _ D P g hg I hI
  with_reducible_and_instances
    have hline (v : HeightOneSpectrum (𝓞 K)) : Nonempty (KPFinitePlaceImageSpace hζ c hc ρ v
        (Dv := D v) (ε := εᵥ) (P := P v) (Q := (P v).weylTwist (hg v)) (I v) ≃ₗ[ℂ] ℂ) :=
      kpFinitePlaceImageLine_of_zero hζ c hc ρ hJ s hs ε hε (ω := ω) hr
        (v := v) (Dv := D v) (P := P v) (g := g v) (hg := hg v) (I := I v) (hI v)
  with_reducible_and_instances
    have htype (v : HeightOneSpectrum (𝓞 K)) : KPFinitePlaceImageType
        hζ c hc ρ (J := J) hJ s hs ε hε (v := v) (Dv := D v) (P := P v)
        (Q := (P v).weylTwist (hg v)) (I v) := by
      let R := kpFinitePlaceImageRepresentation hζ c hc ρ (J := J) hJ s hs v
        (Dv := D v) (ε := εᵥ) (P := P v) (Q := (P v).weylTwist (hg v)) (I v)
      have hirr := Classification.isIrreducible_of_linearEquiv_complex R (hline v).some
      have hreal := hI v
      dsimp only [IsKPFinitePlaceExceptionalRealization] at hreal
      have ha : IsAdmissible R :=
        isAdmissible_kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs ε hε
          (v := v) (Dv := D v) (P := P v) (Q := (P v).weylTwist (hg v)) (I v) hreal.1
      unfold KPFinitePlaceImageType
      exact ⟨ha, hirr, admissibleSchur_scalarEndomorphism R ha hirr⟩
  delta KPFinitePlaceImageType at htype
  refine ⟨?_, ?_, Eventually.of_forall ?_⟩
  · intro v
    with_reducible_and_instances exact (htype v).2.1
  · intro v f
    with_reducible_and_instances exact ((htype v).2.2 f).exists
  · intro v w hw _ x _
    with_reducible_and_instances exact exists_eq_smul_of_linearEquiv_complex (hline v).some hw x

end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000 in
/-- Local irreducibility, scalar endomorphisms and the cofinite fixed-line bound for the
finite-place intertwiner images. -/
theorem kpThetaFiniteLocalTypeStatement : KPThetaFiniteLocalTypeStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff _ ε hε
  by_cases hr : 0 < r
  · with_reducible_and_instances
      exact kpThetaFiniteLocalTypeProperties_of_pos hζ c hc ρ (J := J) hJ s hs ε hε hr hcoeff
  · with_reducible_and_instances
      exact kpThetaFiniteLocalTypeProperties_of_zero hζ c hc ρ (J := J) hJ s hs ε hε
        (Nat.eq_zero_of_not_pos hr)

/-- The global exceptional residue and its finite-place isotypy imply the finite restricted
tensor product factorization. -/
def KPThetaFiniteFactorizationFromResidueAndComponents : Prop :=
  KPExceptionalResidueStatement.{u} → KPThetaFiniteComponentStatement.{u} →
    KPThetaFiniteFactorizationStatement.{u}

theorem kpThetaFiniteFactorizationFromResidueAndComponents :
    KPThetaFiniteFactorizationFromResidueAndComponents.{u} := by
  intro hres hcomp
  exact kpThetaFiniteFactorizationReduction hres hcomp kpThetaFiniteLocalTypeStatement

end Langlands.KazhdanPatterson
