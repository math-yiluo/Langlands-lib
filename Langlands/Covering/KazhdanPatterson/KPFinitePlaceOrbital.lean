import Langlands.TraceFormula.GlobalizationFiniteTest

/-! # Replacing finitely many factors in an orbital integral -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration AdelicGroupAutomorphism

universe u
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- Local factors over a finite set multiplied by a fixed exterior function. -/
def finitePlaceTensor (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    (S : Finset (Langlands.Global.FinitePlace K))
    (t : ∀ v : Langlands.Global.FinitePlace K, PlaceGroupPoints K G (.inr v) → ℂ)
    (w : AdelicGroupPoints K G → ℂ) (x : AdelicGroupPoints K G) : ℂ :=
  (∏ v ∈ S, t v (atPlace K G (.inr v) x)) * w x

/-- Nonvanishing survives replacement by finitely many local tests with
nonvanishing local orbital integrals. -/
def KPFinitePlaceOrbitalStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i)
    [∀ v : Langlands.Global.FinitePlace K, MeasurableSpace (PlaceGroupPoints K G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace K, BorelSpace (PlaceGroupPoints K G (.inr v))]
    [(Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant]
    (δ : normOneSubgroup K G) (θ : normOneSubgroup K G →* normOneSubgroup K G),
    θ = MonoidHom.id _ → (∀ x y : twistedCentralizer θ δ, x * y = y * x) →
    ∀ (μC : Measure (twistedCentralizer θ δ)) [μC.IsMulRightInvariant]
      [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
      (ν : Measure (LeftQuotient (twistedCentralizer θ δ))),
      IsCompatible _ (Measure.haar : Measure (normOneSubgroup K G)) μC ν →
      ∀ (S : Finset (Langlands.Global.FinitePlace K))
        (t b : ∀ v : Langlands.Global.FinitePlace K, PlaceGroupPoints K G (.inr v) → ℂ)
        (w : AdelicGroupPoints K G → ℂ),
        (∀ v ∈ S, ∀ z x, w (z * finitePlacePointInclusion K G v x) = w z) →
        (∀ v ∈ S, LocalOrbitalNonvanishingAt K G v (normOneFinitePlaceProjection K G v δ) (t v)) →
        twistedOrbitalIntegral θ δ ν
          (normOnePositiveAverage K G T i (normalizedPositiveHaarMeasure K G T i hi I e hc)
            (finitePlaceTensor K G S b w)) ≠ 0 →
        twistedOrbitalIntegral θ δ ν
          (normOnePositiveAverage K G T i (normalizedPositiveHaarMeasure K G T i hi I e hc)
            (finitePlaceTensor K G S t w)) ≠ 0

set_option maxHeartbeats 1200000 in
theorem kpFinitePlaceOrbital : KPFinitePlaceOrbitalStatement.{u} := by
  classical
  intro K _ _ G _ _ T i hi _ I _ e hc _ _ _ δ θ hθ hcomm μC _ _ _ ν hν S t b w hw hloc hpos
  rw [← normOneOne_eq_id K G] at hθ
  subst hθ
  have hθ : Continuous (normOneOne K G) := (normOneAut K (1 : Aut G)).continuous
  let ρ := normalizedPositiveHaarMeasure K G T i hi I e hc
  let avg := normOnePositiveAverage K G T i ρ
  induction S using Finset.induction_on generalizing w with
  | empty =>
    have he : finitePlaceTensor K G ∅ t w = finitePlaceTensor K G ∅ b w := by
      funext x
      simp only [finitePlaceTensor, Finset.prod_empty]
    rwa [he]
  | @insert v S hv ih =>
    let w' (x : AdelicGroupPoints K G) := b v (atPlace K G (.inr v) x) * w x
    have hw' : ∀ u ∈ S, ∀ z x, w' (z * finitePlacePointInclusion K G u x) = w' z := by
      intro u hu z x
      unfold w'
      rw [atPlace_mul_finitePlacePointInclusion_of_ne K G (show v ≠ u from fun h => hv (h ▸ hu)),
        hw u (Finset.mem_insert_of_mem hu)]
    have hb : finitePlaceTensor K G (insert v S) b w = finitePlaceTensor K G S b w' := by
      funext x
      simp only [finitePlaceTensor, w', Finset.prod_insert hv]
      ac_rfl
    rw [hb] at hpos
    have hprev := ih w' hw' (fun u hu => hloc u (Finset.mem_insert_of_mem hu)) hpos
    let W := finitePlaceTensor K G S t w
    have hW : ∀ z x, W (z * finitePlacePointInclusion K G v x) = W z := by
      intro z x
      unfold W finitePlaceTensor
      rw [hw v (Finset.mem_insert_self _ _)]
      congr 1
      apply Finset.prod_congr rfl
      intro u hu
      rw [atPlace_mul_finitePlacePointInclusion_of_ne K G (show u ≠ v from fun h => hv (h ▸ hu))]
    have hbefore : finitePlaceTensor K G S t w' = fun x => b v (atPlace K G (.inr v) x) * W x := by
      funext x
      simp only [W, finitePlaceTensor, w']
      ac_rfl
    have hafter : finitePlaceTensor K G (insert v S) t w =
        fun x => t v (atPlace K G (.inr v) x) * W x := by
      funext x
      simp only [W, finitePlaceTensor, Finset.prod_insert hv, mul_assoc]
    rw [hbefore] at hprev
    rw [hafter]
    obtain ⟨μv, _, μCv, _, _, _, νv, hνv, hO⟩ := hloc v (Finset.mem_insert_self _ _)
    obtain ⟨μC', ν', _, _, hR, hc', E, hE⟩ :=
      normOneFinitePlaceOrbital_one K G T i hi I e hc v δ hcomm μv μCv νv hνv
    let := hR
    have hchange := twistedOrbitalIntegral_ne_zero_iff_of_isCompatible _ hθ δ _ hν hc'
    have hbefore' := (hchange (avg _)).mp hprev
    apply (hchange _).mpr
    rw [hE _ W hW] at hbefore' ⊢
    exact mul_ne_zero hO (right_ne_zero_of_mul hbefore')

namespace GlobalizationTensor

open Langlands.HarmonicAnalysis
variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

local instance : DecidableEq (Langlands.Global.FinitePlace K) := Classical.decEq _

variable (S : Finset (Langlands.Global.FinitePlace K))
  (F : ∀ v : Langlands.Global.FinitePlace K, SchwartzBruhat (FiniteLocalGL K n v))
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _

/-- The archimedean kernel times the characteristic function away from `S`. -/
def fullTestOutside (a : ArchimedeanGL.SmoothCompactKernel K n)
    (x : AdelicGroupPoints K GLG) : ℂ :=
  let g := GeneralLinearGroupPoints.adelicHomeomorph K n x
  ArchimedeanGL.kernelToContinuousMap K n a (AdelicGL.infinite K n g) *
    awayCharacteristic K n S (awayComponent K n S g)

theorem fullTest_eq_finitePlaceTensor (a : ArchimedeanGL.SmoothCompactKernel K n) :
    fullTest K n S F a = finitePlaceTensor K GLG S
      (fun v y => F v (localMatrixHomeomorph K n v y)) (fullTestOutside K n S a) := by
  funext x
  have hc (v : Langlands.Global.FinitePlace K) :
      localMatrixHomeomorph K n v (AdelicGroupPoints.atPlace K GLG (.inr v) x) =
        finiteComponent K n v (GeneralLinearGroupPoints.adelicHomeomorph K n x) :=
    (finiteComponent_adelicHomeomorph K n v x).symm
  unfold fullTest finitePlaceTensor fullTestOutside
  rw [adelicTestTensor_finiteTest, Finset.prod_coe_sort S (fun v => F v (finiteComponent K n v
    (GeneralLinearGroupPoints.adelicHomeomorph K n x)))]
  simp only [hc]
  ac_rfl

theorem fullTestOutside_mul_finitePlacePointInclusion (a : ArchimedeanGL.SmoothCompactKernel K n)
    (v : Langlands.Global.FinitePlace K) (hv : v ∈ S) (z : AdelicGroupPoints K GLG)
    (y : PlaceGroupPoints K GLG (.inr v)) :
    fullTestOutside K n S a (z * finitePlacePointInclusion K GLG v y) =
      fullTestOutside K n S a z := by
  let k : FiniteLocalGL K n v := GroupScheme.GeneralLinear.affinePointsHomeomorph (Fin n)
    (CommRingCat.of K) (placeCompletion K (.inr v)) y
  have hg : GeneralLinearGroupPoints.adelicHomeomorph K n (z * finitePlacePointInclusion K GLG v y) =
      GeneralLinearGroupPoints.adelicHomeomorph K n z * includeFinite K n v k := by
    rw [map_mul, finitePlacePointInclusion_eq_ofPlace, adelicHomeomorph_ofPlace]
  have haway : awayComponent K n S (includeFinite K n v k) = 1 := by
    apply RestrictedProduct.ext
    intro w
    have hw : w.val ≠ v := fun he => w.property (he.symm ▸ hv)
    rw [awayComponent_apply, finiteComponent_includeFinite_of_ne K n hw]
    rfl
  unfold fullTestOutside
  simp only [hg, map_mul, infinite_includeFinite, mul_one, haway]

end GlobalizationTensor

end Langlands.TraceFormula
