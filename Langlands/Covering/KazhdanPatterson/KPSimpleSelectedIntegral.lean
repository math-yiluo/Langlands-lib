import Langlands.Covering.KazhdanPatterson.KPAdelicTailIntegralProduct
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceHaar
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedBruhat
import Langlands.Covering.KazhdanPatterson.KPSupportedCorootCoefficient

/-! # The simple intertwining integral over selected places -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter KTheory Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.Global Langlands.Global.AdelicCoordinateExhaustion _root_.MeasureTheory
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection)
open NumberField (mixedEmbedding InfiniteAdeleRing)
open WeilHilbertSymbol (kpRootLevelPlaces)
open scoped Classical

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  completionSecondCountable

universe u

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The finite set of cover places for a selected set of finite places. -/
def kpSelectedCoverPlaces (S : Finset (FinitePlace K)) : Finset V :=
  S.disjSum Finset.univ

theorem coe_kpSelectedCoverPlaces (S : Finset (FinitePlace K)) :
    (kpSelectedCoverPlaces S : Set V) = kpRootLevelPlaces S := by
  ext v
  cases v <;> simp [kpSelectedCoverPlaces, kpRootLevelPlaces]

/-- Express the selected Haar coordinates in the completions of the cover. -/
def kpSelectedCoverCoordinates (S : Finset (FinitePlace K))
    (x : mixedEmbedding.mixedSpace K × (∀ w : S, FiniteCompletion K w.1)) :
    ∀ v : kpSelectedCoverPlaces S, F v.1 := by
  rintro ⟨v | w, h⟩
  · exact (finitePlaceCompletionRingEquiv v).symm
      (x.2 ⟨v, Finset.inl_mem_disjSum.mp h⟩)
  · exact (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x.1 w

theorem continuous_kpSelectedCoverCoordinates (S : Finset (FinitePlace K)) :
    Continuous (kpSelectedCoverCoordinates S) := by
  apply continuous_pi
  rintro ⟨v | w, h⟩
  · exact (finitePlaceCompletionContinuousMulEquiv v).symm.continuous.comp
      ((continuous_apply (⟨v, Finset.inl_mem_disjSum.mp h⟩ : S)).comp continuous_snd)
  · exact (continuous_apply w).comp
      ((continuous_infiniteAdeleCoordinates_symm K).comp continuous_fst)

theorem kpSelectedCoverCoordinates_adele (S : Finset (FinitePlace K)) (t : Adeles K) :
    kpSelectedCoverCoordinates S (kpSelectedPlaceCoordinates S t) =
      fun v : kpSelectedCoverPlaces S => kpAdeleEval v.1 t := by
  funext v
  rcases v with ⟨v | w, h⟩
  · rfl
  · change ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
        (InfiniteAdeleRing.ringEquiv_mixedSpace K t.1)) w = t.1 w
    rw [RingEquiv.symm_apply_apply]

private theorem kpIntegralityOutsideSelectedCoverPlaces {ι : Type*} (i : ι)
    {S : Finset (FinitePlace K)} {Y : ι → Adeles K} (hY : Y ∈ integralOutside ι S) :
    ∀ v ∉ kpSelectedCoverPlaces S, kpAdeleEval v (Y i) ∈ O v := by
  have h := (mem_integralOutside_iff_kpAdeleCoordinatesAt S Y).mp hY
  rintro (v | w) hv
  · exact h v (fun hS => hv (Finset.inl_mem_disjSum.mpr hS)) i
  · exact (hv (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim

section Integral

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

variable {A : Type u} [CommGroup A] {n r : ℕ} [NeZero n]

variable (D : RestrictedProductCocycleData
  (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection (K := K) (n := n) (r := r) (A := A) D

/-- On the families integral outside the selected places, the simple intertwining integral
is the integral in the selected coordinates times the reciprocal lattice covolume. -/
def KPSimpleSelectedIntegralStatement [∀ v : V, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v : V, IsTopologicalGroup (D.localCocycle v).Extension]
    {σ : RationalGL K r →* E} : Prop :=
  letI := D.adelicTopology
  ∀ (U : UnipotentLiftFamily p σ), (∀ γ, p (σ γ) = AdelicGL.rational K r γ) →
    (∀ a : A, a ^ n = 1) →
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    ∀ {i j : Fin r}, i.val + 1 = j.val → ∀ (hne : i ≠ j)
    (S : Finset (FinitePlace K)),
    (∀ v ∉ kpRootLevelPlaces S, v ∈ kpNumberFieldTamePlaces n) →
    ∀ {μ : Measure (Adeles K)}, IsCovolumeOneAdeleHaar μ →
    ∀ (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, (ν w).IsAddHaarMeasure],
    (∀ w, ν w (w.1.adicCompletionIntegers K) = 1) →
    ∀ (f : E → ℂ) (g : E),
    Continuous f →
    (∀ (b : Fin r → Kˣ) (z : E), f (σ (diagonalMatrixUnits K b) * z) = f z) →
    (∀ (X : Matrix (Fin r) (Fin r) (Adeles K)) (z : E), f (borelUnipotentLift U X * z) = f z) →
    (∀ (x k : E), k ∈ D.liftedLevelAway (kpRootLevelPlaces S) →
      f (x * k * g) = f (x * g)) →
    let ι := permutationInversions r (Equiv.swap i j)⁻¹
    (∫ Y in integralOutside ι S, borelIntertwiningIntegrand U (Equiv.swap i j) f g Y
      ∂(Measure.pi fun _ : ι => μ)) =
      ((kpSelectedPlaceCovolume K)⁻¹ : ℝ) *
        ∫ x, f (kpSimpleSelectedBruhatRemainder D hne (kpSelectedCoverPlaces S) ∅
          (kpSelectedCoverCoordinates S x) * g) ∂kpSelectedPlaceMeasure ν

set_option maxHeartbeats 450000 in
theorem kpSetIntegralSimpleSelectedBruhat [∀ v : V, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v : V, IsTopologicalGroup (D.localCocycle v).Extension]
    {σ : RationalGL K r →* E} : KPSimpleSelectedIntegralStatement (σ := σ) D := by
  intro U hσ hA hOpen hπ i j hij hne S hS μ hμ ν hνHaar hν f g hf hfdiag hfupper hfright
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let ι := ↥(permutationInversions r (Equiv.swap i j)⁻¹)
  let : Unique ι := kpAdjacentInversionUnique hij
  let P := kpSelectedCoverPlaces S
  let G x := f (kpSimpleSelectedBruhatRemainder D hne P ∅ (kpSelectedCoverCoordinates S x) * g)
  have hG : Continuous G := hf.comp
    (((continuous_kpSimpleSelectedBruhatRemainder D hA hOpen hπ hne P ∅).comp
      (continuous_kpSelectedCoverCoordinates S)).mul continuous_const)
  have htame : ∀ v ∉ P, v ∈ kpNumberFieldTamePlaces n :=
    fun v hv => hS v (by rwa [← coe_kpSelectedCoverPlaces])
  have hright : ∀ (x k : E), k ∈ D.liftedLevelAway (P : Set V) →
      f (x * k * g) = f (x * g) := by
    rw [coe_kpSelectedCoverPlaces]
    exact hfright
  have hcoroot : kpAdelicCorootLift D hne (1 : Ideles K) = 1 := by
    simpa only [inv_mul_cancel, inv_one] using
      (kpAdelicWeylRootLift_inv_mul D hA hne (1 : Ideles K)).symm
  calc
    _ = ∫ Y in integralOutside ι S, G (kpSelectedPlaceCoordinates S (Y default))
          ∂(Measure.pi fun _ : ι => μ) := by
      refine setIntegral_congr_fun (measurableSet_integralOutside (ι := ι) S) fun Y hY => ?_
      have h := borelIntertwiningIntegrand_eq_selectedBruhat D U hσ hA hij
        P htame ∅ (Set.empty_subset _) f g hfdiag hfupper hright Y 1
        (kpIntegralityOutsideSelectedCoverPlaces default hY)
        (by simp) (fun v _ => by simp)
      have hcoords : kpSimpleSelectedBruhatCoordinates P ∅ (Y default) =
          kpSelectedCoverCoordinates S (kpSelectedPlaceCoordinates S (Y default)) := by
        rw [kpSelectedCoverCoordinates_adele]
        funext v
        simp [kpSimpleSelectedBruhatCoordinates]
      rw [hcoroot, one_mul, hcoords] at h
      exact h
    _ = _ := by
      have h := kpSetIntegralSelectedPlaceHaar (ι := ι) hμ ν hν hG.measurable
      have hIndex : @Unique.fintype ι (inferInstance : Unique ι) =
          Finset.Subtype.fintype (permutationInversions r (Equiv.swap i j)⁻¹) :=
        Subsingleton.elim _ _
      rw [hIndex] at h
      exact h

end Integral

end Langlands.KazhdanPatterson
