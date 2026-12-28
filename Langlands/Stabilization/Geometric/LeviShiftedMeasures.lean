import Langlands.Stabilization.Geometric.LeviRatioFactors
import Langlands.Stabilization.Geometric.RegularCentralShifts

/-! The central phase of the comparison of stable and product measures. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj NNReal ENNReal

universe u w
namespace Langlands.Stabilization.Geometric
open OrbitalLift StableShift GeometricTests Ordinary.RationalTest Descent
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  orbitMeasurableSpace orbitBorelSpace orbitSnd orbitLC orbitT2

theorem OrbitalLift.massRatio_scale {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    {x : H} (m n : QuotientMeasure x) : MassRatio m n (orbitalScale m n) := by
  have := n.regular
  have hp : 0 < n.ν Set.univ := pos_iff_ne_zero.mpr (Measure.measure_univ_eq_zero.not.mpr n.nonzero)
  obtain ⟨k,hk⟩ := (Measure.exists_measure_inter_spanningSets_pos _).mpr hp
  refine ⟨_,hk.ne',((measure_mono Set.inter_subset_right).trans_lt
    (measure_spanningSets_lt_top n.ν k)).ne,?_⟩
  rw [orbitalScale_spec m n, Measure.smul_apply]
  rfl

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    {δ : ζ.RegularStableClass V}

namespace DistributionBasis.RegularLifts
variable (L : DistributionBasis.RegularLifts δ)

def centralOffset : W.Points V :=
  let c : ↥δ.orbits := ⟨δ.nonempty.choose,δ.nonempty.choose_spec⟩
  offsets W ⟨L.component c,(L.point c).val⟩

theorem centralOffset_eq (c : ↥δ.orbits) :
    offsets W ⟨L.component c,(L.point c).val⟩ = L.centralOffset := by
  let d : ↥δ.orbits := ⟨δ.nonempty.choose,δ.nonempty.choose_spec⟩
  have hx : (⟨L.component c,(L.point c).val⟩ : M.Points V) ∈ c.val.val := by
    rw [← L.represents]
    exact W.mem_orbit _ _ _
  exact offsets_stable (y := ⟨L.component d,(L.point d).val⟩)
    (δ.regular c.val c.property _ hx) (L.stable c d)

theorem move_offset (T : GeometricTests ζ V) (c : ↥δ.orbits)
    {j : M.Indices V} {y : W.domain V j} (hy : (⟨j,y.val⟩ : M.Points V) ∈ c.val.val) :
    ∃ n : QuotientMeasure y, MovedBy (L.measure c) n
      (L.centralOffset⁻¹ * offsets W ⟨j,y.val⟩) := by
  have ho := hy
  rw [← L.represents] at ho
  obtain ⟨z,n,hn⟩ := exists_movedBy T (L.measure c) (y := y) ho
  have he : offsets W ⟨j,y.val⟩ = z * L.centralOffset := by
    obtain ⟨g,hg,_⟩ := hn
    exact (offsets_translate (x := ⟨L.component c,(L.point c).val⟩) z g.val
      (δ.regular c.val c.property _ hy) hg).trans (congrArg (z * ·) (L.centralOffset_eq c))
  rw [he,mul_comm z,inv_mul_cancel_left]
  exact ⟨n,hn⟩

end DistributionBasis.RegularLifts

namespace LeviMeasuredPlaces
open RegularOrbit
variable {K : ArchCompact W V} {D : LeviMeasuredPlaces.{u,w} ζ K}
    (A : D.FactorChoice δ) (N : B.RegularNormalization)

def pointShift (D : LeviMeasuredPlaces.{u,w} ζ K) (i : V) (q : (D.places.tests i).Index) :
    W.LocalPoints i.val :=
  offset (W.localTorus i.val) ⟨(D.argument i q).j,(D.argument i q).y⟩

def shifted (D : LeviMeasuredPlaces.{u,w} ζ K)
    (n : ∀ i (q : (D.places.tests i).Index), QuotientMeasure (D.argument i q).y) :
    D.LocalNormalization := ⟨n,D.pointShift⟩

namespace FactorChoice
variable (p : Allowed δ)

private theorem transport_exists :
    ∃ m : QuotientMeasure (D.lift (A.indices p.val) (A.argument T.arch p).property),
      MovedBy ((N.lifts δ).measure ((factorEquiv δ T.arch).symm p)) m
        ((N.lifts δ).centralOffset⁻¹ * (fun i => D.pointShift i (A.indices p.val i))) :=
  (N.lifts δ).move_offset T ((factorEquiv δ T.arch).symm p)
    (y := D.lift (A.indices p.val) (A.argument T.arch p).property) (A.belongs T.arch p)

def transported : QuotientMeasure (D.lift (A.indices p.val) (A.argument T.arch p).property) :=
  (transport_exists A N p).choose

theorem transported_spec :
    MovedBy ((N.lifts δ).measure ((factorEquiv δ T.arch).symm p)) (A.transported N p)
      ((N.lifts δ).centralOffset⁻¹ * (fun i => D.pointShift i (A.indices p.val i))) :=
  (transport_exists A N p).choose_spec

variable (n : ∀ i (q : (D.places.tests i).Index), QuotientMeasure (D.argument i q).y)

/-- The positive discrepancy between reference product and transported measure. -/
def volumeScale : ℝ≥0 :=
  orbitalScale ((D.shifted n).referenceProduct A T.arch p) (A.transported N p)

def volumeUnit : ℂˣ :=
  scaleUnit ((D.shifted n).referenceProduct A T.arch p) (A.transported N p)

set_option maxHeartbeats 900000 in
/-- With arbitrary local reference measures, the extra factor in the
stable sum is precisely the positive quotient volume scale. -/
theorem ratio_exact :
    ∃ a : ℂˣ, ∀ p : Allowed δ, A.ratio N p = a * A.volumeUnit N p n *
      ∏ i, (D.shifted n).weight i (A.indices p.val i) := by
  obtain ⟨a,ha⟩ := N.orbitalRatio δ
  let z := (N.lifts δ).centralOffset⁻¹
  refine ⟨(ζ.onPlaces V z)⁻¹ * a,fun p => ?_⟩
  let d := (factorEquiv δ T.arch).symm p
  let q := A.indices p.val
  let hq := (A.argument T.arch p).property
  let m := (D.shifted n).referenceProduct A T.arch p
  have he := (ha d).moved (A.transported_spec N p)
  have hv := he.product (D.measures q hq) (fun i => n i (q i))
    (orbitalScale_ne_zero m (A.transported N p)) (massRatio_scale m (A.transported N p))
  have hs := (N.hasIntegral δ d).spec (y := D.lift q hq) (A.belongs T.arch p)
    (productMeasure T.arch _ (D.measures q hq))
  refine (hs.unique hv).trans ?_
  change (∏ i, scaleUnit (D.argument i (q i)).m (n i (q i))) * A.volumeUnit N p n *
    ((ζ.onPlaces V (z * (fun i => D.pointShift i (q i))))⁻¹ * a) =
    (ζ.onPlaces V z)⁻¹ * a * A.volumeUnit N p n * ∏ i, (D.shifted n).weight i (q i)
  rw [map_mul,mul_inv]
  simp only [LocalNormalization.weight,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  change _ = (ζ.onPlaces V z)⁻¹ * a * A.volumeUnit N p n *
    ((∏ i, scaleUnit (D.argument i (q i)).m (n i (q i))) *
      (ζ.onPlaces V (fun i => D.pointShift i (q i)))⁻¹)
  ac_rfl

theorem factors_iff_constant :
    (∃ a : ℂˣ, ∀ p : Allowed δ, A.ratio N p =
      a * ∏ i, (D.shifted n).weight i (A.indices p.val i)) ↔
    ∀ p q : Allowed δ, A.volumeUnit N p n = A.volumeUnit N q n := by
  obtain ⟨a,ha⟩ := A.ratio_exact N n
  constructor
  · rintro ⟨b,hb⟩ p q
    have he (v : Allowed δ) : a * A.volumeUnit N v n = b :=
      mul_right_cancel ((ha v).symm.trans (hb v))
    exact mul_left_cancel ((he p).trans (he q).symm)
  · intro h
    obtain ⟨d,hd⟩ := δ.nonempty
    let q := factorEquiv δ T.arch ⟨d,hd⟩
    refine ⟨a * A.volumeUnit N q n,fun p => ?_⟩
    rw [ha,h p q]

theorem matches_of_volume (b : ℝ≥0) (hb : b ≠ 0)
    (h : ∀ p : Allowed δ, MassRatio ((D.shifted n).referenceProduct A T.arch p)
      (A.transported N p) b) : (D.shifted n).Matches A N :=
  ⟨(N.lifts δ).centralOffset⁻¹,b,hb,fun p => ⟨_,A.transported_spec N p,h p⟩⟩

theorem matches_of_constant (h : ∀ p q : Allowed δ, A.volumeScale N p n = A.volumeScale N q n) :
    (D.shifted n).Matches A N := by
  obtain ⟨d,hd⟩ := δ.nonempty
  let q := factorEquiv δ T.arch ⟨d,hd⟩
  apply A.matches_of_volume N n (A.volumeScale N q n) (orbitalScale_ne_zero _ _)
  intro p
  rw [← h p q]
  exact massRatio_scale _ _

end FactorChoice
end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
