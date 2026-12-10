import Langlands.Covering.KazhdanPatterson.KPSimpleTameSphericalSlice
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedEulerIntegral

/-! # Adding a tame place to the selected simple intertwining integral

See `KPSimpleTamePlaceStep.md`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open _root_.MeasureTheory Filter IsDedekindDomain KTheory ValuativeRel
open NumberField hiding FinitePlace
open GlobalClassFieldTheory.Reciprocity
open Langlands.Global hiding FinitePlace InfinitePlace
open Langlands.Global (FinitePlace)
open Langlands.Global.AdelicCoordinateExhaustion Langlands.Global.RankinSelbergGlobal.RectangleTate
open Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal Langlands.LocalFactor.Archimedean
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  completionSecondCountable completionLocallyCompact finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

private abbrev SelectedCoordinates (S : Finset (Langlands.Global.FinitePlace K)) :=
  mixedEmbedding.mixedSpace K × (∀ w : S, FiniteCompletion K w.1)

section Product

variable (S : Finset (Langlands.Global.FinitePlace K)) (v : Langlands.Global.FinitePlace K)
  (hv : v ∉ S)

set_option quotPrecheck false in
local notation "S'" => (S ∪ ({v} : Finset (Langlands.Global.FinitePlace K)))
local notation "X" => SelectedCoordinates S
local notation "X'" => SelectedCoordinates S'
local notation "F" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)

private def insertCoordinate : X × FiniteCompletion K v ≃ᵐ X' :=
  let e := (MeasurableEquiv.piUnique (fun w : ({v} : Finset (Langlands.Global.FinitePlace K)) =>
    FiniteCompletion K w.1)).symm
  let union := MeasurableEquiv.piFinsetUnion (π := FiniteCompletion K) (Finset.disjoint_singleton_right.mpr hv)
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
    (((MeasurableEquiv.refl _).prodCongr e).trans union))

private theorem measurePreserving_insertCoordinate (ν : ∀ w : Langlands.Global.FinitePlace K, Measure (FiniteCompletion K w))
    [∀ w, (ν w).IsAddHaarMeasure] :
    MeasurePreserving (insertCoordinate S v hv)
      ((kpSelectedPlaceMeasure (fun w : S => ν w.1)).prod (ν v))
      (kpSelectedPlaceMeasure (S := S') (fun w => ν w.1)) := by
  let e := (MeasurableEquiv.piUnique (fun w : ({v} : Finset (Langlands.Global.FinitePlace K)) =>
    FiniteCompletion K w.1)).symm
  have he : MeasurePreserving e (ν v) (Measure.pi fun w : ({v} : Finset (Langlands.Global.FinitePlace K)) => ν w.1) :=
    (measurePreserving_piUnique (fun w : ({v} : Finset (Langlands.Global.FinitePlace K)) => ν w.1)).symm _
  have hu := measurePreserving_piFinsetUnion (Finset.disjoint_singleton_right.mpr hv) ν
  let μInf := (Measure.pi fun _ : {w : InfinitePlace K // w.IsReal} => (volume : Measure ℝ)).prod
    (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} => complexStandardMeasure.measure)
  have h := hu.comp ((MeasurePreserving.id (Measure.pi fun w : S => ν w.1)).prod he)
  exact ((MeasurePreserving.id μInf).prod h).comp
    (measurePreserving_prodAssoc μInf (Measure.pi fun w : S => ν w.1) (ν v))

private theorem insertCoordinate_left (x : X) (b : FiniteCompletion K v) {w : Langlands.Global.FinitePlace K}
    (hw : w ∈ S) (hw' : w ∈ S') : (insertCoordinate S v hv (x, b)).2 ⟨w, hw'⟩ = x.2 ⟨w, hw⟩ := by
  change Equiv.piFinsetUnion (FiniteCompletion K) _ (_, _) _ = _
  exact Equiv.piFinsetUnion_left _ _ hw hw'

private theorem insertCoordinate_right (x : X) (b : FiniteCompletion K v) (hv' : v ∈ S') :
    (insertCoordinate S v hv (x, b)).2 ⟨v, hv'⟩ = b := by
  change Equiv.piFinsetUnion (FiniteCompletion K) _ (_, _) _ = _
  rw [Equiv.piFinsetUnion_right _ _ (Finset.mem_singleton_self v) hv']
  rfl

private def insertAdele (x : X) (a : F) : Adeles K :=
  kpSelectedProductAdele S (kpSelectedProductCoordinates S x) + kpAdeleSingle (.inl v) a

include hv in
private theorem eval_insertAdele_left (x : X) (a : F) (w : kpSelectedCoverPlaces S) :
    kpAdeleEval w.1 (insertAdele S v x a) = kpSelectedCoverCoordinates S x w := by
  have hw : w.1 ≠ Sum.inl v := by
    rintro h
    apply hv
    exact Finset.inl_mem_disjSum.mp (h ▸ w.property)
  rw [insertAdele, map_add, kpAdeleEval_kpSelectedProductAdele_mem, kpSelectedProductToCover_comp,
    kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne hw, add_zero]

include hv in
private theorem eval_insertAdele_right (x : X) (a : F) :
    kpAdeleEval (.inl v) (insertAdele S v x a) = a := by
  have hq : (Sum.inl v : KTheory.NumberFieldPlace K) ∉ kpSelectedCoverPlaces S :=
    fun h => hv (Finset.inl_mem_disjSum.mp h)
  rw [insertAdele, map_add, kpAdeleEval_kpSelectedProductAdele_notMem _ _ hq,
    kpAdeleEval_kpAdeleSingle_self, zero_add]

private theorem eval_insertAdele_off (x : X) (a : F) {w : KTheory.NumberFieldPlace K}
    (hw : w ∉ kpSelectedCoverPlaces S') : kpAdeleEval w (insertAdele S v x a) = 0 := by
  have hwS : w ∉ kpSelectedCoverPlaces S := by
    obtain (w | w) := w
    · exact fun h => hw (Finset.inl_mem_disjSum.mpr (Finset.mem_union_left _ (Finset.inl_mem_disjSum.mp h)))
    · exact fun _ => hw (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))
  have hwq : w ≠ Sum.inl v := fun h => hw (h.symm ▸ Finset.inl_mem_disjSum.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self v)))
  rw [insertAdele, map_add, kpAdeleEval_kpSelectedProductAdele_notMem _ _ hwS,
    kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne hwq, add_zero]

private theorem insertCoordinate_adele (x : X) (a : F) :
    kpSelectedCoverCoordinates S' (insertCoordinate S v hv (x, finitePlaceCompletionRingEquiv v a)) =
      fun w : kpSelectedCoverPlaces S' => kpAdeleEval w.1 (insertAdele S v x a) := by
  funext w
  rcases w with ⟨w | w, hw⟩
  · have hw' : w ∈ S' := Finset.inl_mem_disjSum.mp hw
    change (finitePlaceCompletionRingEquiv w).symm
        ((insertCoordinate S v hv (x, finitePlaceCompletionRingEquiv v a)).2 ⟨w, hw'⟩) = _
    rcases Finset.mem_union.mp hw' with h | h
    · rw [insertCoordinate_left _ _ _ _ _ h hw', eval_insertAdele_left S v hv x a
        ⟨.inl w, Finset.inl_mem_disjSum.mpr h⟩]
      rfl
    · have hEq : w = v := Finset.mem_singleton.mp h
      subst w
      rw [insertCoordinate_right, RingEquiv.symm_apply_apply, eval_insertAdele_right S v hv]
  · change (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x.1 w = _
    rw [eval_insertAdele_left S v hv x a ⟨.inr w, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩]
    rfl

open Langlands.Global.HeckeEulerProduct in
private theorem insertHaar_normalization (ν : Measure (FiniteCompletion K v))
    (hν : ν (v.adicCompletionIntegers K) = 1) :
    letI : MeasurableSpace F := borel _
    (ν.map (finitePlaceCompletionRingEquiv v).symm) ((valuation F).integer : Set F) = 1 := by
  let : MeasurableSpace F := borel _
  let : BorelSpace F := ⟨rfl⟩
  let e := (finitePlaceCompletionContinuousMulEquiv v).toHomeomorph
  change (ν.map e.symm) ((valuation F).integer : Set F) = 1
  rw [Measure.map_apply e.symm.continuous.measurable
    (Valuation.isOpen_integer (v := valuation F)).measurableSet]
  convert hν using 2
  ext x
  change ((finitePlaceCompletionRingEquiv v).symm x ∈ (valuation F).integer) ↔ _
  rw [← FML.ord_nonneg_iff_mem_integer, ← FML.ord_one F, FML.ord_le_ord_iff,
    finitePlaceCompletion_vle_iff v, norm_one]
  have he : ‖(finitePlaceCompletionRingEquiv v).symm x‖ = ‖x‖ := by
    have h := (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero (map_zero _)
      ((finitePlaceCompletionRingEquiv v).symm x)
    change ‖(finitePlaceCompletionRingEquiv v) ((finitePlaceCompletionRingEquiv v).symm x)‖ = _ at h
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm
  rw [he]
  exact ⟨mem_adicCompletionIntegers_of_norm_le_one v, norm_le_one_of_mem_adicCompletionIntegers v⟩

end Product

variable {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

local notation "V" => KTheory.NumberFieldPlace K
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)
local notation "W" => kpSimpleCorootWeight (K := K) (n := n)

omit [NumberField K] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

variable [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v : Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (σ γ) = AdelicGL.rational K r γ)

local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ coefficient_pow hσ

set_option maxHeartbeats 650000 in
/-- Adding a tame finite place to the integration region multiplies the
restricted simple intertwining integral by the trivial local spherical quotient. -/
def KPSimpleTamePlaceStepStatement : Prop :=
  letI := (D₀).adelicTopology
  letI : MeasurableSpace (Adeles K) := borel _
  (∀ w : V, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K w)ˣ),
    ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
  ∀ (μ : Measure (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (ν : ∀ v : FinitePlace K, Measure (FiniteCompletion K v)) [∀ v, (ν v).IsAddHaarMeasure],
  (∀ v, ν v (v.adicCompletionIntegers K) = 1) →
  ∀ {i j : Fin r} (_hij : i.val + 1 = j.val) (hne : i ≠ j) (S : Finset (FinitePlace K)),
  (∀ v ∉ kpRootLevelPlaces S, v ∈ kpNumberFieldTamePlaces n) →
  ∀ (G : ℂ → E → ℂ) (g : E), Continuous (Function.uncurry G) →
  (∀ z a y, G z (inl (D₀).cocycle a * y) = (ε a : ℂ) * G z y) →
  (∀ (z : ℂ) (b : Fin r → Kˣ) (y : E), G z (σ (diagonalMatrixUnits K b) * y) = G z y) →
  (∀ (z : ℂ) (X : Matrix (Fin r) (Fin r) (Adeles K)) (y : E), G z (borelUnipotentLift U X * y) = G z y) →
  (∀ (z : ℂ) (y k : E), k ∈ (D₀).liftedLevelAway (kpRootLevelPlaces S) → G z (y * k * g) = G z (y * g)) →
  (∀ (z : ℂ) (a b : _root_.IdeleGroup K) (y : E),
    ((W z (e (b ^ n * a)))⁻¹ : ℂˣ) * G z (kpAdelicCorootLift D₀ hne (e (b ^ n * a)) * y) =
      ((W z (e a))⁻¹ : ℂˣ) * G z (kpAdelicCorootLift D₀ hne (e a) * y)) →
  ∀ v ∉ S, ∀ (z : ℂ), 0 < z.re →
    let ι := permutationInversions r (Equiv.swap i j)⁻¹
    let f := borelIntertwiningIntegrand U (Equiv.swap i j) (G z) g
    let μI := Measure.pi fun _ : ι => μ
    (∫ y in integralOutside ι (insert v S), f y ∂μI) =
      (kpFiniteEulerRatio v z)⁻¹ * ∫ y in integralOutside ι S, f y ∂μI

set_option maxHeartbeats 2000000 in
/-- Integrate the tame slice by Fubini in the selected coordinates. -/
theorem kpSimpleTamePlaceStep : KPSimpleTamePlaceStepStatement hζ c hc ρ hJ s hs hOpen hπ σ hσ := by
  intro hcoeff ε hε μ hμ ν hνHaar hν i j hij hne S hS G g hG hgen hdiag hupper hright hcov v hv z hz
  classical
  let := (D₀).adelicTopology
  let : MeasurableSpace (Adeles K) := borel _
  let T := S ∪ ({v} : Finset (FinitePlace K))
  let P := kpSelectedCoverPlaces S
  let q : V := .inl v
  let F := AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
  let ι := ↥(permutationInversions r (Equiv.swap i j)⁻¹)
  let : Unique ι := kpAdjacentInversionUnique hij
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  have hq : q ∉ P := fun h => hv (Finset.inl_mem_disjSum.mp h)
  have hvTame : q ∈ kpNumberFieldTamePlaces n := hS q hv
  have hT (w : V) (hw : w ∉ kpRootLevelPlaces T) : w ∈ kpNumberFieldTamePlaces n := by
    apply hS w
    cases w with
    | inl w => exact fun h => hw (Finset.mem_union_left _ h)
    | inr _ => exact fun _ => hw trivial
  have hRightT (z : ℂ) (y k : E) (hk : k ∈ (D₀).liftedLevelAway (kpRootLevelPlaces T)) :
      G z (y * k * g) = G z (y * g) := by
    refine hright z y k ?_
    obtain ⟨a, ha, ha', rfl⟩ := (D₀).mem_liftedLevelAway_iff.mp hk
    refine (D₀).mem_liftedLevelAway_iff.mpr ⟨a, ha, fun w hw => ha' w ?_, rfl⟩
    cases w with
    | inl w => exact Finset.mem_union_left _ hw
    | inr _ => trivial
  have hcont : Continuous (G z) := hG.comp (continuous_const.prodMk continuous_id)
  dsimp only
  rw [← Finset.union_singleton]
  change (∫ y in integralOutside ι T, borelIntertwiningIntegrand U (Equiv.swap i j) (G z) g y
      ∂Measure.pi (fun _ : ι => μ)) = _
  rw [kpSetIntegralSimpleSelectedBruhat D₀ U hσ hA hOpen hπ hij hne T hT hμ
      (fun w : T => ν w.1) (fun w => hν w.1) _ _ hcont (hdiag z) (hupper z) (hRightT z),
    kpSetIntegralSimpleSelectedBruhat D₀ U hσ hA hOpen hπ hij hne S hS hμ
      (fun w : S => ν w.1) (fun w => hν w.1) _ _ hcont (hdiag z) (hupper z) (hright z)]
  let fS (x : SelectedCoordinates S) := G z (kpSimpleSelectedBruhatRemainder D₀ hne P ∅
    (kpSelectedCoverCoordinates S x) * g)
  let fT (x : SelectedCoordinates T) := G z (kpSimpleSelectedBruhatRemainder D₀ hne (kpSelectedCoverPlaces T) ∅
    (kpSelectedCoverCoordinates T x) * g)
  let μS := kpSelectedPlaceMeasure (fun w : S => ν w.1)
  let μT := kpSelectedPlaceMeasure (fun w : T => ν w.1)
  let : SigmaFinite μS := by
    unfold μS kpSelectedPlaceMeasure
    infer_instance
  have hIntegral : Integrable fT μT := by
    have h := (kpSimpleSelectedEulerIntegral D₀ hne T (fun w => ν w.1) U hσ hA hij
      (fun w hw => hT w (by rwa [← coe_kpSelectedCoverPlaces])) hOpen hπ hζ
      (fun w => hν w.1) G g hG hdiag hupper
      (fun z y k hk => hRightT z y k (by rwa [← coe_kpSelectedCoverPlaces])) hcov).1 z hz
    have hm := measurePreserving_kpSelectedProductCoordinates T (fun w => ν w.1) (fun w => inferInstance)
    have he := (hm.integrable_comp_emb (kpSelectedProductCoordinates T).toMeasurableEquiv.measurableEmbedding).mpr h
    change Integrable (fun x => G z (kpSimpleSelectedBruhatRemainder D₀ hne (kpSelectedCoverPlaces T) ∅
      (kpSelectedProductToCover T (kpSelectedProductCoordinates T x)) * g)) μT at he
    simpa only [kpSelectedProductToCover_comp, fT] using he
  let : MeasurableSpace F := borel _
  let : BorelSpace F := ⟨rfl⟩
  let η : F ≃ᵐ FiniteCompletion K v :=
    (finitePlaceCompletionContinuousMulEquiv v).toHomeomorph.toMeasurableEquiv
  let κ := (ν v).map η.symm
  have hη : MeasurePreserving η κ (ν v) :=
    (show MeasurePreserving η.symm (ν v) κ from ⟨η.symm.measurable, rfl⟩).symm _
  let : κ.IsAddHaarMeasure := (finitePlaceCompletionRingEquiv v).symm.toAddEquiv.isAddHaarMeasure_map
    (ν v) (finitePlaceCompletionContinuousMulEquiv v).symm.continuous
      (finitePlaceCompletionContinuousMulEquiv v).continuous
  let jn := ((MeasurableEquiv.refl (SelectedCoordinates S)).prodCongr η).trans (insertCoordinate S v hv)
  have hjn : MeasurePreserving jn (μS.prod κ) μT :=
    (measurePreserving_insertCoordinate S v hv ν).comp ((MeasurePreserving.id μS).prod hη)
  let ψ (x : SelectedCoordinates S × F) := fT (jn x)
  have hψ : Integrable ψ (μS.prod κ) := (hjn.integrable_comp_emb jn.measurableEmbedding).mpr hIntegral
  have hslice : ∀ᵐ x ∂μS, (∫ a, ψ (x, a) ∂κ) = (kpFiniteEulerRatio v z)⁻¹ * fS x := by
    filter_upwards [hψ.prod_right_ae] with x hx
    have hEq (a : F) : ψ (x, a) = borelIntertwiningIntegrand U (Equiv.swap i j) (G z) g
        (fun _ : ι => insertAdele S v x a) := by
      let t := insertAdele S v x a
      have he := borelIntertwiningIntegrand_eq_selectedBruhat D₀ U hσ hA hij
        (kpSelectedCoverPlaces T) (fun w hw => hT w (by rwa [← coe_kpSelectedCoverPlaces]))
        ∅ (Set.empty_subset _) (G z) g (hdiag z) (hupper z)
        (fun y k hk => hRightT z y k (by rwa [← coe_kpSelectedCoverPlaces]))
        (fun _ : ι => t) 1 (fun w hw => by rw [eval_insertAdele_off S v x a hw]; exact zero_mem _)
        (by simp) (fun w _ => by simp)
      have hone : kpAdelicCorootLift D₀ hne (1 : Ideles K) = 1 := by
        simpa only [inv_mul_cancel, inv_one] using
          (kpAdelicWeylRootLift_inv_mul D₀ hA hne (1 : Ideles K)).symm
      change G z (kpSimpleSelectedBruhatRemainder D₀ hne (kpSelectedCoverPlaces T) ∅
        (kpSelectedCoverCoordinates T (insertCoordinate S v hv (x, finitePlaceCompletionRingEquiv v a))) * g) = _
      rw [insertCoordinate_adele S v hv x a]
      have hcoords : kpSimpleSelectedBruhatCoordinates (kpSelectedCoverPlaces T) ∅ t =
          fun w : kpSelectedCoverPlaces T => kpAdeleEval w.1 t := by
        funext w
        simp [kpSimpleSelectedBruhatCoordinates]
      change G z (kpSimpleSelectedBruhatRemainder D₀ hne (kpSelectedCoverPlaces T) ∅
        (fun w : kpSelectedCoverPlaces T => kpAdeleEval w.1 t) * g) = _
      rw [← hcoords]
      simpa only [hone, one_mul] using he.symm
    have hP : insert q P = kpSelectedCoverPlaces T := by
      ext w
      rcases w with w | w <;> simp [P, q, T, kpSelectedCoverPlaces]
    have hpt (a : F) :
        (a ∈ kpNumberFieldIntegralRings q → ψ (x, a) = fS x) ∧
        (a⁻¹ ∈ kpNumberFieldIntegralRings q → ∀ A : Ideles K,
          kpAdeleEval q (A : Adeles K) = a⁻¹ → (∀ w ≠ q, kpAdeleEval w (A : Adeles K) = 1) →
          ψ (x, a) = G z (kpAdelicCorootLift D₀ hne A * kpSimpleSelectedBruhatRemainder D₀ hne P ∅
            (kpSelectedCoverCoordinates S x) * g)) := by
      rw [hEq]
      have h := kpSimpleTameSlice D₀ U hσ hA hij hne P
        (fun w hw => hS w (by rwa [← coe_kpSelectedCoverPlaces])) (G z) g (hdiag z) (hupper z)
        (fun y k hk => hright z y k (by rwa [← coe_kpSelectedCoverPlaces])) q hq
        (fun _ : ι => insertAdele S v x a) (fun w hw => by
          rw [hP] at hw
          rw [eval_insertAdele_off S v x a hw]
          exact zero_mem _)
      dsimp only at h
      have hcoords : kpSimpleSelectedBruhatCoordinates P ∅ (insertAdele S v x a) =
          kpSelectedCoverCoordinates S x := by
        funext w
        simpa [kpSimpleSelectedBruhatCoordinates] using eval_insertAdele_left S v hv x a w
      rw [hcoords, eval_insertAdele_right S v hv x a] at h
      exact h
    have hpow (a : Ideles K) (y : E) :
        G z (kpAdelicCorootLift D₀ hne (a ^ n) * y) = (W z (a ^ n) : ℂ) * G z y := by
      have hone : kpAdelicCorootLift D₀ hne (1 : Ideles K) = 1 := by
        simpa only [inv_mul_cancel, inv_one] using
          (kpAdelicWeylRootLift_inv_mul D₀ hA hne (1 : Ideles K)).symm
      have h := hcov z 1 ((e).symm a) y
      simp only [map_one, mul_one, map_pow, MulEquiv.apply_symm_apply, inv_one, Units.val_one,
        hone, one_mul, Units.val_inv_eq_inv_val] at h
      rw [map_pow (W z), ← h, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
    refine kpSimpleTameSphericalSlice hζ c hc ρ hJ s hs v hne P hcoeff hq hvTame ε hε (G z) g
      (kpSelectedCoverCoordinates S x) z hz (hgen z)
      (fun y k hk => hright z y k (by rwa [← coe_kpSelectedCoverPlaces])) hpow κ
      (insertHaar_normalization v (ν v) (hν v)) (fun a => ψ (x, a)) hx (fun a => (hpt a).1) ?_
    intro a ha _
    have haInv : ((a⁻¹ : Fˣ) : F) = (a : F)⁻¹ := Units.val_inv_eq_inv_val _
    have ha' : (a : F)⁻¹ ∈ kpNumberFieldIntegralRings q := haInv ▸ ha
    exact (hpt (a : F)).2 ha' (kpPlaceIdeleInclusion q a⁻¹)
      ((kpAdeleEval_kpPlaceIdeleInclusion_self q a⁻¹).trans haInv) (fun w hw =>
        kpAdeleEval_kpPlaceIdeleInclusion_of_ne hw a⁻¹)
  have hTI : ∫ y, fT y ∂μT = (kpFiniteEulerRatio v z)⁻¹ * ∫ y, fS y ∂μS := by
    rw [← hjn.integral_comp' fT, show (∫ y, fT (jn y) ∂(μS.prod κ)) = ∫ y, ψ y ∂(μS.prod κ) from rfl,
      integral_prod _ hψ, integral_congr_ae hslice, integral_const_mul]
  change _ * (∫ y, fT y ∂μT) = (kpFiniteEulerRatio v z)⁻¹ * (_ * (∫ y, fS y ∂μS))
  rw [hTI, mul_left_comm]

end Langlands.KazhdanPatterson.WeilHilbertSymbol
