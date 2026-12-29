import Langlands.Stabilization.Geometric.RegularStableSum

/-! Product of unweighted stable evaluations on coherent local lifts. -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj NNReal

universe u w
namespace Langlands.Stabilization.Geometric
open OrbitalLift GeometricTests Ordinary.RationalTest LeviMeasuredPlaces RegularOrbit StableShift
open Langlands.Stabilization.Geometric.Descent
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  orbitMeasurableSpace orbitBorelSpace orbitSnd orbitLC orbitT2

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {D : LeviMeasuredPlaces.{u,w} ζ K}
    {δ : ζ.RegularStableClass V}

namespace DistributionBasis.RegularLifts
variable (L : DistributionBasis.RegularLifts δ)

def localPoint (b : ↥δ.orbits) (i : V) : (M.localGroup i.val).toMultipleGroup.points :=
  atPlace i ⟨L.component b,(L.point b).val⟩

theorem occurs (b : ↥δ.orbits) (i : V) : Occurs δ i (L.localPoint b i) := by
  refine ⟨b.val,b.property,⟨L.component b,(L.point b).val⟩,?_,rfl⟩
  rw [← L.represents]
  exact W.mem_orbit _ _ _

theorem offset_localPoint (b : ↥δ.orbits) (i : V) :
    offset (W.localTorus i.val) (L.localPoint b i) = L.centralOffset i :=
  congrFun (L.centralOffset_eq b) i

end DistributionBasis.RegularLifts

namespace HaarFamily
variable (P : HaarFamily W V) (h : D.CoversRegular)
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)

/-- Common normalization of the lifts relative to the specified orbital basis. -/
def basisScale (N : B.RegularNormalization) (δ : ζ.RegularStableClass V) : ℂˣ :=
  (N.orbitalRatio δ).choose

set_option maxHeartbeats 1600000 in
theorem multiplier_eq (δ : ζ.RegularStableClass V) :
    P.multiplier h N hw δ = ζ.onPlaces V (N.lifts δ).centralOffset * basisScale N δ := by
  let A := localChoices h δ
  obtain ⟨b,hb⟩ := δ.nonempty
  let p : FactorChoice.Allowed δ := factorEquiv δ hV ⟨b,hb⟩
  let d := (factorEquiv δ hV).symm p
  let q := A.indices p.val
  let hq := (A.argument hV p).property
  let n := P.reference D
  let z := (N.lifts δ).centralOffset⁻¹
  let m := (D.shifted n).referenceProduct A hV p
  have hv : A.volumeUnit N p n = 1 := by
    apply Units.ext
    change (↑(A.volumeScale N p n) : ℂ) = 1
    rw [A.volumeScale_one N n (P.reference_compatible D N hw A)]
    simp
  have he := ((N.orbitalRatio δ).choose_spec d).moved (A.transported_spec N p)
  have hprod := he.product (D.measures q hq) (fun i => n i (q i))
    (orbitalScale_ne_zero m (A.transported N p)) (massRatio_scale m (A.transported N p))
  have hs := (N.hasIntegral δ d).spec (y := D.lift q hq) (A.belongs hV p)
    (productMeasure hV _ (D.measures q hq))
  apply mul_right_cancel (b := ∏ i, localRatios h (P.weights D) δ i (p.val i))
  refine ((P.factors D N h hw).choose_spec δ p).symm.trans ((hs.unique hprod).trans ?_)
  change (∏ i, scaleUnit (D.argument i (q i)).m (n i (q i))) * A.volumeUnit N p n *
    ((ζ.onPlaces V (z * (fun i => D.pointShift i (q i))))⁻¹ * basisScale N δ) =
    ζ.onPlaces V (N.lifts δ).centralOffset * basisScale N δ *
      ∏ i, (D.shifted n).weight i (q i)
  have hz : ζ.onPlaces V z = (ζ.onPlaces V (N.lifts δ).centralOffset)⁻¹ := map_inv _ _
  rw [hv,mul_one,map_mul,mul_inv,hz,inv_inv]
  simp only [LocalNormalization.weight,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  change _ = ζ.onPlaces V (N.lifts δ).centralOffset * basisScale N δ *
    ((∏ i, scaleUnit (D.argument i (q i)).m (n i (q i))) *
      (ζ.onPlaces V (fun i => D.pointShift i (q i)))⁻¹)
  ac_rfl

variable (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

set_option maxHeartbeats 1000000 in
include hw in
theorem stable_product (f : D.places.functions l s) (g : ∀ i, (D.places.tests i).Test)
    (hf : ∀ x : M.Points V, f.val x = ∏ i, D.places.embed i (g i) ⟨x.1 i,x.2 i⟩)
    (b : ↥δ.orbits) :
    (basisScale N δ : ℂ) * stableRead N (D.stableSpan l s hV hp c B f) δ =
    ∏ i : V, P.stableEvaluation i h ((N.lifts δ).occurs b i)
      ((P.projectionTests h i).classOf (g i)) := by
  have ht := P.table_span h N hw l s hp c f (componentsOf δ) (joint_components δ)
  rw [P.table_components] at ht
  have he := LeviEpsilon.regular_product (P.projectionTests h) D.places.embed D.places.faithful
    s (D.places.special l s) D.places.ordinary f g hf
  have e := ht.trans (congrFun he (componentsOf δ))
  change (P.multiplier h N hw δ : ℂ) * stableRead N (D.stableSpan l s hV hp c B f) δ =
    ∏ i : V, (P.projectionTests h i).orbital (componentsOf δ i) (g i) at e
  rw [P.multiplier_eq h N hw,Units.val_mul,mul_assoc] at e
  simp only [stableEvaluation,LinearMap.smul_apply,smul_eq_mul,
    DistributionBasis.RegularLifts.offset_localPoint,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  rw [← Units.coe_prod]
  change _ = (ζ.onPlaces V (N.lifts δ).centralOffset : ℂ)⁻¹ *
    ∏ i : V, (P.projectionTests h i).orbital (componentsOf δ i) (g i)
  rw [← e,inv_mul_cancel_left₀ (Units.ne_zero (ζ.onPlaces V (N.lifts δ).centralOffset))]

include hw h in
theorem stable_product_integrals (f : D.places.functions l s) (g : ∀ i, (D.places.tests i).Test)
    (hf : ∀ x : M.Points V, f.val x = ∏ i, D.places.embed i (g i) ⟨x.1 i,x.2 i⟩)
    (b : ↥δ.orbits) {J : V → Type*} [∀ i, Fintype (J i)]
    (x : ∀ i : V, J i → (M.localGroup i.val).toMultipleGroup.points)
    (hx : ∀ i, Representatives W i ((N.lifts δ).localPoint b i) (x i))
    (m : ∀ (i : V) (a : J i), QuotientMeasure (x i a).2)
    (hm : ∀ i a, P.LocalAt i (x i a).1 (m i a)) :
    (basisScale N δ : ℂ) * B.regularStableSum δ
      ⟨f.val ∘ forgetHeight W V,(D.places.bounds l s hp hV c f).2.1⟩ =
    ∏ i : V, stableSum (M := M) i (x i) (m i) (D.places.embed i (g i)) := by
  refine (P.stable_product h N hw l s hp c f g hf b).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  exact stableEvaluation_apply (P.regularImages N hw) hV i h ((N.lifts δ).occurs b i)
    (hx i) (hm i) (g i)

end HaarFamily
end Langlands.Stabilization.Geometric
