import Langlands.Covering.KazhdanPatterson.KPTraceDoubleMatchAt
import Langlands.Covering.KazhdanPatterson.KPTraceArchPowerCentre
import Langlands.Covering.KazhdanPatterson.KPTraceFibreHaar
import Langlands.Covering.KazhdanPatterson.KPTraceRealScalarSquare

/-! # Centre averages at a real place of a double cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open KTheory NumberField GeneralLinear _root_.Topology
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open NormalizedTwoCocycle.Extension (projection inl)
open KPArchRadial.ComplexPlace
attribute [local instance] trivialCoefficientAction

/-- Descent through the fibre product, retaining an auxiliary parameter. -/
theorem continuous_kpTraceFibre {G H L X : Type*} [Group G] [Group H] [Group L]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [TopologicalSpace L] [T2Space L] [TopologicalSpace X]
    (p : G →* L) (q : H →* L) (hp : Continuous p) (hq : Continuous q)
    (hs : ∀ y, ∃ x, p x = q y) (f : G × X → ℂ) (g : H × X → ℂ) (hf : Continuous f)
    (he : ∀ x y, p x = q y → ∀ t, f (x,t) = g (y,t)) : Continuous g := by
  let P := kpTraceFibreProduct p q
  have hc : IsClosed (P : Set (G × H)) := isClosed_eq (hp.comp continuous_fst) (hq.comp continuous_snd)
  have : LocallyCompactSpace P := hc.locallyCompactSpace
  have : SecondCountableTopology P := IsEmbedding.subtypeVal.secondCountableTopology
  let r := (MonoidHom.snd G H).comp P.subtype
  have hr : Continuous r := continuous_snd.comp continuous_subtype_val
  have hrs : Function.Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨⟨(x,y),hx⟩,rfl⟩
  have hro : IsOpenQuotientMap r := ⟨hrs,hr,r.isOpenMap_of_sigmaCompact hrs hr⟩
  rw [← (hro.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
  have h : g ∘ Prod.map r (id : X → X) = fun x : P × X => f (x.1.val.1,x.2) :=
    funext fun x => (he _ _ x.1.property _).symm
  rw [h]
  exact hf.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {c : ℤ}
  {hζ : (primitiveRoots 2 K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "F" => (placeCompletion K w)
local notation "L" => (GeneralLinear (r+1) F)
local notation "T" => (C.datum.localCocycle w)
local notation "E" => (NormalizedTwoCocycle.Extension T)
local notation "Z" => (Subgroup.center E)
local notation "ι" => (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r))
local notation "A" => (C.realPlaceSpinCover hv)

variable (ξ : Subgroup.center (GeneralLinear (r+1) (placeCompletion K (.inr v))) →* ℂˣ)
    (η : Subgroup.center (C.datum.localCocycle (.inr v)).Extension →* ℂˣ)

/-- The scalar integrand obtained by replacing a central element with a Bruhat lift. -/
def realScalarIntegrand (u : E → ℂ) (t : Fˣ × E) : ℂ :=
  u (C.kpInfiniteScalarLift v t.1 * t.2) * (ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) t.1) : ℂ)

private local instance : TopologicalSpace E := C.topology w

private theorem scalar_fibre_eq (h : C.ArchPowerCharacters v ξ η)
    (u : E → ℂ) (hu : (A).IsPositiveSpinRadial u) (z : Z) (a : Fˣ)
    (he : C.archCentreProj v z = archScalarSquare v r a) (y : E) :
    u (z.val * y) * (η z : ℂ) = C.realScalarIntegrand ξ u (a,y) := by
  obtain ⟨hz,hη⟩ := h.2.2.2 a
  let t : Z := ⟨_,hz⟩
  have hker : z.val * t.val⁻¹ ∈ (inl T).range := by
    rw [NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection, MonoidHom.mem_ker, map_mul, map_inv]
    change projection T z.val * (projection T (C.kpInfiniteScalarLift v a))⁻¹ = 1
    rw [C.projection_kpInfiniteScalarLift]
    exact mul_inv_eq_one.mpr he
  obtain ⟨b,hb⟩ := hker
  let s : Z := ⟨inl T b, (T).inl_mem_center b⟩
  have hz' : z = s * t := Subtype.ext (mul_inv_eq_iff_eq_mul.mp hb.symm)
  rw [hz', Subgroup.coe_mul, mul_assoc, C.realPlaceSpinCover_genuine hv u hu b, map_mul,
    show η s = C.ε.val b from h.2.2.1 b, show η t = ξ (ι a) from hη, Units.val_mul,
    mul_mul_mul_comm, ← Units.val_mul]
  change ((C.ε.val b)⁻¹ * C.ε.val b : ℂˣ).val * _ = _
  rw [inv_mul_cancel, Units.val_one, one_mul]
  rfl

/-- A single positive rescaling works for all continuous positive spin radial tests.
The scalar integrand is continuous jointly in the scalar and the cover variable. -/
theorem exists_realCentreAverage [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    [MeasurableSpace Z] [BorelSpace Z] (m : Measure Fˣ) [m.IsHaarMeasure]
    (p : Measure Z) [p.IsHaarMeasure] (h : C.ArchPowerCharacters v ξ η) :
    ∃ d : ℝ, 0 < d ∧ ∀ u : E → ℂ, Continuous u → (A).IsPositiveSpinRadial u →
      Continuous (C.realScalarIntegrand ξ u) ∧ ∀ y ∈ (A).positive,
        centerAverage p η (fun x => (d : ℂ) * u x) y =
          ∫ a, C.realScalarIntegrand ξ u (a,y) ∂m := by
  have := C.group w
  obtain ⟨_,_,_⟩ := kpTrace_place_topology K (r+1) w
  obtain ⟨_,_,_⟩ := kpTrace_local_cover_topology T (C.proj w)
  obtain ⟨_,_⟩ := completion_units_topology v
  have hz : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hz.locallyCompactSpace
  have : SecondCountableTopology Z := IsEmbedding.subtypeVal.secondCountableTopology
  have hp : Continuous (C.archCentreProj v) := (C.proj w).continuous.comp continuous_subtype_val
  have hq : Continuous (archScalarSquare v r) :=
    GeneralLinear.scalarContinuous.continuous.comp (continuous_pow 2)
  have hs (a : Fˣ) : ∃ z, C.archCentreProj v z = archScalarSquare v r a :=
    ⟨⟨_,(h.2.2.2 a).choose⟩,C.projection_kpInfiniteScalarLift a⟩
  obtain ⟨d,hd,he⟩ := exists_kpTraceFibreScale _ _ hp hq (C.finite_ker_archCentreProj v)
    (finite_ker_archScalarSquare (r := r) (v := v)) hs (C.isOpen_archCentreProj_preimage hv) p m
  refine ⟨d,hd, fun u hu hU => ?_⟩
  let f := fun t : Z × E => u (t.1.val * t.2) * (η t.1 : ℂ)
  have hf : Continuous f := (hu.comp ((continuous_subtype_val.comp continuous_fst).mul
    continuous_snd)).mul (Units.continuous_val.comp (h.2.1.comp continuous_fst))
  refine ⟨continuous_kpTraceFibre _ _ hp hq hs f _ hf (C.scalar_fibre_eq hv ξ η h u hU), ?_⟩
  intro y hy
  have he' := he (fun z => f (z,y)) (fun a => C.realScalarIntegrand ξ u (a,y))
    (hf.comp (continuous_id.prodMk continuous_const)) (fun z h' => ?_)
    (fun z a hza => C.scalar_fibre_eq hv ξ η h u hU z a hza y)
  · rw [← he'.2, ← integral_const_mul]
    unfold centerAverage f
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_assoc _ _ _)
  · have hn := mt (C.archCentreProj_mem_iff hv z).mpr h'
    unfold f
    rw [hU.vanish _ (mt ((A).positive.mul_mem_cancel_right hy).mp hn),zero_mul]

end KPTraceCoverData
end Langlands.KazhdanPatterson
