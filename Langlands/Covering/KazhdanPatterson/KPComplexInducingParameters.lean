import Langlands.Covering.KazhdanPatterson.KPComplexPlaceAdelicSplitting
import Langlands.Covering.KazhdanPatterson.KPComplexLiftHeight
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceFlatRestriction
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement

/-! # Common inducing parameters for complex restrictions of Eisenstein sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Filter Set NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

open Langlands.KTheory Langlands.Archimedean Langlands.Global.PrimitiveAdelicHeight
open scoped Classical Matrix.Norms.Operator

section Splitting

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K w)))
  (ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

/-- Continuous splittings at all infinite places of the Weil cover. -/
theorem exists_kpComplexPlaceLiftFamily
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ), ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹) :
    ∃ j : KPComplexPlaceLiftFamily D₀, IsKPComplexPlaceSplitting D₀ j := by
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  let hw (w : NumberField.InfinitePlace K) := IsTotallyComplex.isComplex w
  have hρ (w : NumberField.InfinitePlace K) : ρ (.inr w) = 1 :=
    kpComplexPlaceKernelCharacter K n hζ w r (hw w) (hc (.inr w)) (ρ (.inr w)) _
      (Or.inr rfl) (hcoeff (.inr w))
  let e (w : NumberField.InfinitePlace K) := kpComplexPlaceLinearEquiv (hw w) r
  let j : KPComplexPlaceLiftFamily (D₀) := fun w =>
    (WeilHilbertSymbol.kpComplexPlaceSplitting hζ (hw w) c hc ρ hJ s hs
      (hρ w)).comp (e w).symm.toMonoidHom
  have hj (w : NumberField.InfinitePlace K) (g : Langlands.GeneralLinear r ℂ) :
      projection ((D₀).localCocycle (.inr w)) (j w g) = (e w).symm g := rfl
  refine ⟨j, fun w => ⟨?_, fun g => (congrArg (e w) (hj w g)).trans ((e w).apply_symm_apply g)⟩⟩
  have hec : Continuous (e w).symm := by
    apply Units.continuous_map
    exact continuous_matrix fun i k =>
      (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex (hw w)).symm.continuous.comp
        (continuous_apply k |>.comp (continuous_apply i))
  exact continuous_lift_of_isLocalHomeomorph (hπ (.inr w))
    (powerMapOpenAtOne_generalLinear r n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    ((D₀).localCocycle (.inr w)).ker_projection_le_center
    (((D₀).localCocycle (.inr w)).ker_projection_pow n hA)
    (e w).symm.toMonoidHom hec (j w) (hj w)

end Splitting

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

variable (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ) {ε : A →* ℂˣ}

local notation "S" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω

local notation "Place" => NumberField.InfinitePlace K

/-- All restrictions along the split complex factors, at arbitrary base points,
lie in principal series with parameters determined by the inducing character. -/
def HasKPComplexInducingParameters (j : KPComplexPlaceLiftFamily D) : Prop :=
    ∃ (k : Place → Fin r → ℤ) (s : Place → Fin r → ℂ),
      ∀ f ∈ S, ∀ (v : Place) (g : E),
        (fun x => f (D.localEmbedding (.inr v) (j v x) * g)) ∈
          principalSeries ℂ r (kpComplexCharacterFamily (k v) (s v))

set_option maxHeartbeats 1500000 in
theorem exists_kpComplexInducingParameters (hω : IsKPEisensteinCharacter D c σ ε ω)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j) :
    HasKPComplexInducingParameters D c hOpen hπ hA σ hσ ω j := by
  let _ := D.adelicTopology
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let q (v : Place) := (D.localEmbedding (.inr v)).comp (j v)
  let P (v : Place) := ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex v)
  have hq (v : Place) (x : GeneralLinear r ℂ) : p (q v x) = (P v).inclusion r x :=
    projection_localEmbedding_kpComplexSplitting (j := j) (fun w => (hj w).2) v x
  have hqc (v : Place) : Continuous (q v) :=
    (D.continuous_localEmbedding hOpen (.inr v)).comp (hj v).1
  choose k s hdiag hflat using fun v : Place => kpComplexPlaceFlatRestriction D c
    (IsTotallyComplex.isComplex v) U ω hA hω.1 (q v) (hq v) (hqc v)
  refine ⟨k, s, ?_⟩
  intro f hf v g
  let hT := kpPowerCenterPreimage_le_borelTorusPreimage D c
  have hind (ν : Fin r → ℂ) : IsBorelInducedLaw p U (kpPowerCenterPreimage D c)
      (kpPowerCenterPreimage_le_borelPreimage D c) (kpEisensteinTwist D c ν ω)
        (flatBorelFamily p f ν) := by
    have htw : ω * borelTorusTwist hT ν = kpEisensteinTwist D c ν ω := by
      ext m
      rw [MonoidHom.mul_apply, Units.val_mul,
        borelTorusTwist_apply hT ν (kpPowerCenterCoordinates_spec D c m).symm,
        kpEisensteinTwist_apply]
    rw [← htw]
    exact isBorelInducedLaw_of_isFlatBorelFamily U (kpPowerCenterPreimage_le_borelPreimage D c)
      hT hf.1.1.2.2.2 (isFlatBorelFamily_flatBorelFamily p f) ν
  let a := (P v).component (p g)
  let g₀ := (q v a)⁻¹ * g
  have hg₀ : (P v).component (p g₀) = 1 := by
    simp only [g₀, map_mul, map_inv, hq, ArchimedeanPlaceModel.component_inclusion, a,
      inv_mul_cancel]
  have hg : q v a * g₀ = g := by simp [g₀]
  let L := kpComplexPlaceFlatFamily D (q v) g₀ (s v) f (s v)
  have hL : L ∈ principalSeries ℂ r (kpComplexCharacterFamily (k v) (s v)) :=
    (hflat v f hf.1.1.2.1 hind g₀ hg₀).1 (s v)
  have hLa : (fun x => L (x * a)) ∈ principalSeries ℂ r (kpComplexCharacterFamily (k v) (s v)) :=
    ⟨hL.1.comp (contMDiff_id.mul contMDiff_const), fun t b x => by
      simpa only [mul_assoc] using hL.2 t b (x * a)⟩
  simp [L, kpComplexPlaceFlatFamily, flatBorelFamily_zero, borelIwasawaHeightCharacter,
    map_mul, mul_assoc, hg] at hLa
  exact hLa

end Langlands.KazhdanPatterson
