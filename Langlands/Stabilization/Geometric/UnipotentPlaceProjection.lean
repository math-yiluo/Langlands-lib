import Langlands.Stabilization.Geometric.UnipotentOrbitalSlice
import Langlands.Stabilization.Geometric.UnipotentLocalClasses
import Langlands.Stabilization.Geometric.UnipotentParabolicMeasure
import Langlands.Stabilization.Geometric.LeviHeightHaar

/-! # Restriction of a height-domain orbit to fewer places -/

noncomputable section
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open MeasureTheory Topology Set
open scoped Classical CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.PlaceProjection

attribute [local instance] Component.pointTopology component_group component_hausdorff
  GeometricTests.partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V S : Finset (Place F)} (h : V ⊆ S) {i : G.Index}

/-- Points and their height subgroup in the component of a fixed global index. -/
abbrev Points (i : G.Index) (V : Finset (Place F)) := G.ComponentPoints V (G.indices V i)

abbrev Height (Z : GlobalCentralTorus G) (i : G.Index) (V : Finset (Place F)) :=
  ↥(Z.domain V (G.indices V i))

def part : Points i S →* Points i V where
  toFun x v := x ⟨v.val,h v.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_part : Continuous (part h (i := i)) :=
  continuous_pi fun v => continuous_apply (⟨v.val,h v.property⟩ : S)

/-- Pad the projection by the identity off the preimage of the old height group. -/
def project (x : Height Z i S) : Height Z i V :=
  if hx : part h x.val ∈ Z.domain V (G.indices V i) then ⟨_,hx⟩ else 1

theorem project_val {x : Height Z i S} (hx : part h x.val ∈ Z.domain V (G.indices V i)) :
    (project h x).val = part h x.val := by rw [project, dite_eq_left hx]

theorem measurable_project : Measurable (project h : Height Z i S → Height Z i V) := by
  let := borel (Points i V)
  have : BorelSpace (Points i V) := ⟨rfl⟩
  have hc := OrbitalLift.closed_domain Z V (G.indices V i)
  have hemb : IsClosedEmbedding (fun a : Height Z i V => a.val) := hc.isClosedEmbedding_subtypeVal
  apply hemb.measurableEmbedding.measurable_comp_iff.mp
  let f : Height Z i S → Points i V := fun x => part h x.val
  have hf : Continuous f := (continuous_part h).comp continuous_subtype_val
  have he : Subtype.val ∘ (project h : Height Z i S → Height Z i V) =
      (f ⁻¹' (Z.domain V (G.indices V i) : Set (Points i V))).piecewise f (fun _ => 1) := by
    funext x
    by_cases hx : part h x.val ∈ Z.domain V (G.indices V i) <;>
      simp [Set.piecewise, project, f, hx]
  rw [he]
  exact hf.measurable.piecewise (hc.preimage hf).measurableSet measurable_const

variable [DecidableEq (Place F)]

/-- Reassemble two tuples of points from complementary sets of places. -/
def combine (x : Points i V) (y : Points i (S \ V)) : Points i S :=
  fun v => if hv : v.val ∈ V then x ⟨v.val,hv⟩ else y ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,hv⟩⟩

theorem part_combine (x : Points i V) (y : Points i (S \ V)) : part h (combine x y) = x := by
  funext v
  exact dite_eq_left v.property

theorem extra_combine (x : Points i V) (y : Points i (S \ V)) :
    part Finset.sdiff_subset (combine x y) = y := by
  funext v
  exact dite_eq_right (Finset.mem_sdiff.mp v.property).2

theorem combine_part (x : Points i S) :
    combine (part h x) (part (Finset.sdiff_subset : S \ V ⊆ S) x) = x := by
  funext v
  unfold combine
  split <;> rfl

theorem continuous_combine : Continuous (fun a : Points i V × Points i (S \ V) => combine a.1 a.2) := by
  apply continuous_pi
  intro v
  by_cases hv : v.val ∈ V
  · simp only [combine, dite_eq_left hv]
    exact (continuous_apply _).comp continuous_fst
  · simp only [combine, dite_eq_right hv]
    exact (continuous_apply _).comp continuous_snd

variable {x : Height Z i S} {y : Height Z i V}
    (hy : IsConj y.val (part h x.val))

omit [DecidableEq (Place F)] in
include hy in
theorem part_mem (a : Height Z i S) (ha : IsConj x a) :
    part h a.val ∈ Z.domain V (G.indices V i) := by
  have he := hy.trans (((part h).comp (Z.domain S (G.indices S i)).subtype).map_isConj ha)
  obtain ⟨g,hg⟩ := isConj_iff.mp he
  change g * y.val * g⁻¹ = part h a.val at hg
  rw [← hg]
  exact (Z.normal_domain V (G.indices V i)).conj_mem _ y.property _

omit [DecidableEq (Place F)] in
include hy in
theorem project_conj (hv : Z.HeightCorrection V) (a : Height Z i S) (ha : IsConj x a) :
    IsConj y (project h a) := by
  have he := hy.trans (((part h).comp (Z.domain S (G.indices S i)).subtype).map_isConj ha)
  obtain ⟨g,hg⟩ := isConj_iff.mp he
  obtain ⟨l,hl⟩ := hv.conjugator _ y.val (part h a.val)
    (fun v => isConj_iff.mpr ⟨g v,congrFun hg v⟩)
  refine isConj_iff.mpr ⟨l,Subtype.ext ?_⟩
  rw [project_val h (part_mem h hy a ha)]
  exact hl

/-- The constraint on the new coordinates. -/
def window (K : Set (Points i (S \ V))) : Set (Height Z i S) :=
  {a | part Finset.sdiff_subset a.val ∈ K}

variable (K : Set (Points i (S \ V)))

theorem isOpen_window (hk : IsOpen K) : IsOpen (window (Z := Z) K) :=
  hk.preimage ((continuous_part Finset.sdiff_subset).comp continuous_subtype_val)

include hy in
theorem compact_bound (hk : IsCompact K) (C : Set (Height Z i V)) (hc : IsCompact C) :
    ∃ T : Set (Height Z i S), IsCompact T ∧ ∀ a, IsConj x a → a ∈ window K → project h a ∈ C → a ∈ T := by
  have he := (OrbitalLift.closed_domain Z S (G.indices S i)).isClosedEmbedding_subtypeVal
  have ht := ((hc.image continuous_subtype_val).prod hk).image continuous_combine
  refine ⟨_,he.isCompact_preimage ht,?_⟩
  intro a ha hu hp
  exact ⟨(part h a.val,part Finset.sdiff_subset a.val),
    ⟨⟨_,hp,project_val h (part_mem h hy a ha)⟩,hu⟩,combine_part h _⟩

include hy in
theorem lift_conj (hs : Z.HeightCorrection S) (g : Height Z i V) :
    ∃ l : Height Z i S, (∀ a, l⁻¹ * a * l ∈ window K ↔ a ∈ window K) ∧
      ∀ a, IsConj x a → g⁻¹ * project h a * g = project h (l⁻¹ * a * l) := by
  let b : Points i S := combine g.val 1
  obtain ⟨z,hz,hbz⟩ := hs _ b
  let l : Height Z i S := ⟨b * z,hbz⟩
  have he (a : Height Z i S) : (l⁻¹ * a * l).val = b⁻¹ * a.val * b := by
    change (b * z)⁻¹ * a.val * (b * z) = _
    rw [mul_inv_rev, mul_assoc z⁻¹, mul_assoc z⁻¹,
      ← mul_assoc (b⁻¹ * a.val), Subgroup.mem_center_iff.mp hz, inv_mul_cancel_left]
  refine ⟨l,fun a => ?_,fun a ha => ?_⟩
  · unfold window
    simp only [mem_ofPred_eq, he, map_mul, map_inv, b, extra_combine, inv_one, one_mul, mul_one]
  · have ha' := ha.trans (isConj_iff.mpr ⟨l⁻¹,show l⁻¹ * a * (l⁻¹)⁻¹ = l⁻¹ * a * l by rw [inv_inv]⟩)
    apply Subtype.ext
    rw [project_val h (part_mem h hy _ ha'), he, map_mul, map_mul, map_inv]
    simp only [b, part_combine, Subgroup.coe_mul, Subgroup.coe_inv, project_val h (part_mem h hy _ ha)]

theorem window_meets (hs : Z.HeightCorrection S)
    (hx : ∃ b ∈ K, IsConj (part Finset.sdiff_subset x.val) b) :
    ∃ a ∈ window K, IsConj x a := by
  obtain ⟨b,hb,hxb⟩ := hx
  obtain ⟨t,ht⟩ := isConj_iff.mp hxb
  let d : Points i S := combine (1 : Points i V) t
  obtain ⟨l,hl⟩ := hs.conjugator (G.indices S i) x.val (d * x.val * d⁻¹)
    (fun v => isConj_iff.mpr ⟨d v,rfl⟩)
  refine ⟨l * x * l⁻¹, ?_, isConj_iff.mpr ⟨l,rfl⟩⟩
  change part Finset.sdiff_subset (MulAut.conj l.val x.val) ∈ K
  rw [hl, map_mul, map_mul, map_inv]
  simpa only [d, extra_combine, ht] using hb

include hy in
theorem eval_window (hc : ConjugacyMeasureStatement.{u})
    (hv : Z.HeightCorrection V) (hs : Z.HeightCorrection S)
    (hk : IsCompact K) (ho : IsOpen K) (hx : ∃ b ∈ K, IsConj (part Finset.sdiff_subset x.val) b)
    (m : OrbitalLift.QuotientMeasure x) [IsFiniteMeasureOnCompacts m.image]
    (n : OrbitalLift.QuotientMeasure y) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ (f : Height Z i V → ℂ), Continuous f → ∀ F : Height Z i S → ℂ,
      (∀ a, IsConj x a → F a = (window K).indicator (f ∘ project h) a) →
      m.eval F = ((c : ℝ) : ℂ) * n.eval f :=
  m.eval_slice hc n (isOpen_window K ho) (window_meets K hs hx) (measurable_project h)
    (compact_bound h hy K hk) (lift_conj h hy K hs) (project_conj h hy hv)

end Langlands.Stabilization.Geometric.PlaceProjection
