import Langlands.Stabilization.Geometric.FullStableTests
import Langlands.Stabilization.Geometric.RegularStableSum
import Langlands.Stabilization.Geometric.RegularOrbitSupport

/-! # Tests by finite geometric fibres on the full product -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u t
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift Ordinary.RationalTest RegularOrbit
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology orbitMeasurableSpace orbitBorelSpace

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : Z.Character}
    (K : ArchCompact Z V) (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)

/-- Retain the quotient measure in the index, so that sums can be read with their
prescribed measures even for fibres away from the height subgroup. -/
def measuredPlaces (hζ : ζ.IsUnitary) : LeviMeasuredPlaces.{u,u} ζ K where
  unitary := hζ
  frame := frame
  arch w _ := Σ j, Σ x : {x // ((G.localGroup (.inl w)).component j).StronglyRegular x},
    QuotientMeasure x.val
  orbit w hw a := measuredArch ζ K w hw a.2.1.property a.2.2
  indices v _ j := Σ x : {x // ((G.localGroup (.inr v)).component j).StronglyRegular x},
    QuotientMeasure x.val
  finite _ _ _ a := measuredFinite G a.1.property a.2

abbrev measuredIndex (i : V) (p : (G.localGroup i.val).toMultipleGroup.points)
    (hp : ((G.localGroup i.val).component p.1).StronglyRegular p.2) (m : QuotientMeasure p.2) :
    ((measuredPlaces K frame hζ).places.tests i).Index := by
  rcases i with ⟨w|v,hv⟩ <;> exact ⟨p.1,⟨p.2,hp⟩,m⟩

theorem measuredIndex_argument (i : V) (p : (G.localGroup i.val).toMultipleGroup.points)
    (hp : ((G.localGroup i.val).component p.1).StronglyRegular p.2) (m : QuotientMeasure p.2) :
    (measuredPlaces K frame hζ).argument i (measuredIndex K frame hζ i p hp m) =
      ⟨p.1,p.2,m⟩ := by
  rcases i with ⟨w|v,hv⟩ <;> rfl

theorem measuredPlaces_cover : (measuredPlaces K frame hζ).CoversRegular := by
  intro i j x hx
  let m := (regular_measure G hx).some
  refine ⟨measuredIndex K frame hζ i ⟨j,x⟩ hx m, ?_⟩
  rw [measuredIndex_argument]

theorem measuredIndex_value (i : V) (p : (G.localGroup i.val).toMultipleGroup.points)
    (hp : ((G.localGroup i.val).component p.1).StronglyRegular p.2) (m : QuotientMeasure p.2)
    (f : ((measuredPlaces K frame hζ).places.tests i).Test) :
    ((measuredPlaces K frame hζ).places.tests i).orbital (measuredIndex K frame hζ i p hp m) f =
      orbitalIntegral p.2 m.ν (fun y => (measuredPlaces K frame hζ).places.embed i f ⟨p.1,y⟩) := by
  have e := ((measuredPlaces K frame hζ).local_value i (measuredIndex K frame hζ i p hp m) f).2
  rw [measuredIndex_argument] at e
  exact e.symm

namespace HaarFamily

/-- A finite presentation of a regular geometric fibre at a single place. -/
structure Fibre (P : HaarFamily Z V) (i : V) where
  point : (G.localGroup i.val).toMultipleGroup.points
  regular : RegularAt Z i point
  J : Type u
  [finite : Fintype J]
  x : J → (G.localGroup i.val).toMultipleGroup.points
  reps : Representatives Z i point x
  m : ∀ j, QuotientMeasure (x j).2
  compatible : ∀ j, P.LocalAt i (x j).1 (m j)

attribute [instance] Fibre.finite

variable (P : HaarFamily Z V)

abbrev Fibre.index {P : HaarFamily Z V} {i : V} (r : P.Fibre i) (b : r.J) :=
  measuredIndex K frame hζ i (r.x b) (r.reps.regular b).1 (r.m b)

def fibreRows (i : V) (r : P.Fibre i) : ((measuredPlaces K frame hζ).places.tests i).Index →₀ ℂ :=
  ∑ b, Finsupp.single (r.index K frame hζ b) 1

abbrev fibreTests := (measuredPlaces K frame hζ).localRows (P.fibreRows K frame hζ)

theorem fibre_value (i : V) (r : P.Fibre i) (f : ((measuredPlaces K frame hζ).places.tests i).Test) :
    (P.fibreTests K frame hζ i).orbital r f =
      stableSum (M := G) i r.x r.m ((measuredPlaces K frame hζ).places.embed i f) := by
  change actRows (P.fibreRows K frame hζ i)
    (fun q => ((measuredPlaces K frame hζ).places.tests i).orbital q f) r = _
  rw [actRows_apply, fibreRows, map_sum]
  unfold stableSum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finsupp.linearCombination_single, one_smul]
  exact measuredIndex_value K frame hζ i _ _ _ f

/-- Every projection from a global regular stable class is included. -/
theorem fibre_of_occurs (hP : P.RegularImages ζ) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {i : V} {δ : ζ.RegularStableClass V} {p : (G.localGroup i.val).toMultipleGroup.points}
    (hp : Occurs δ i p) : ∃ r : P.Fibre i, r.point = p := by
  obtain ⟨x,hx,-⟩ := representatives hV hp
  obtain ⟨m,hm⟩ := measures_for hP hV i hp hx
  exact ⟨⟨p,hp.regular,_,x,hx,m,hm⟩,rfl⟩

end HaarFamily

namespace FullTestProducts
open HaarFamily
variable {K} {TV : GeometricTests ζ V} {H : V → Type t}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] (D : FullTestProducts TV H)
    (P : HaarFamily Z V)
    (a : ∀ i, H i →ₗ[ℂ] ((measuredPlaces K frame hζ).places.tests i).Test)
    (ha : ∀ i, ((measuredPlaces K frame hζ).places.embed i).comp (a i) = D.r i)

abbrev fibreValues := D.rowReadings (measuredPlaces K frame hζ) a (P.fibreRows K frame hζ)

variable (R : ∀ i, P.Fibre i)

theorem fibreValues_sum (f : D.space) : D.fibreValues frame hζ P a f R =
    ∑ b : ∀ i, (R i).J, D.measuredValues (measuredPlaces K frame hζ) a f
      (fun i => (R i).index K frame hζ (b i)) := by
  let L := D.measuredValues (measuredPlaces K frame hζ) a
  let e : D.space →ₗ[ℂ] ℂ := ∑ b : ∀ i, (R i).J,
    (LinearMap.proj (fun i => (R i).index K frame hζ (b i))).comp L
  suffices h : (LinearMap.proj R).comp (D.fibreValues frame hζ P a) = e by
    simpa only [e,L,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.sum_apply] using
      LinearMap.congr_fun h f
  apply ProductEvaluation.ext_products (p := orbitalProduct D.r) (P := fun _ => True)
  intro g _
  change tensorRows (P.fibreRows K frame hζ) (D.measuredValues _ a (D.prod g)) R = e (D.prod g)
  let z := fun i q => ((measuredPlaces K frame hζ).places.tests i).orbital q (a i (g i))
  rw [measuredValues_prod, tensorRows_product (P.fibreRows K frame hζ) z]
  simp only [fibreRows, actRows_apply, map_sum, Finsupp.linearCombination_single, one_smul,
    e, L, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, measuredValues_prod]
  exact Fintype.prod_sum _

include ha in
theorem fibreValues_product (g : ∀ i, H i) : D.fibreValues frame hζ P a (D.prod g) R =
    ∏ i, stableSum (M := G) i (R i).x (R i).m (D.r i (g i)) := by
  change tensorRows (P.fibreRows K frame hζ) (D.measuredValues _ a (D.prod g)) R = _
  let z := fun i q => ((measuredPlaces K frame hζ).places.tests i).orbital q (a i (g i))
  rw [measuredValues_prod, tensorRows_product (P.fibreRows K frame hζ) z]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← ha i,LinearMap.comp_apply]
  exact P.fibre_value K frame hζ i (R i) (a i (g i))

include ha in
theorem fibreValues_integral (f : D.space) : D.fibreValues frame hζ P a f R =
    ∑ b : ∀ i, (R i).J, let q := fun i => (R i).index K frame hζ (b i)
      ∫ z, (measuredPlaces K frame hζ).fullPull q (onComponents G V f.val) z
        ∂((measuredPlaces K frame hζ).fullMeasure q).ν := by
  rw [fibreValues_sum]
  exact Finset.sum_congr rfl fun _ _ => (D.measuredValues_integral _ a ha _ f).2.symm

include ha in
theorem twoPlaceZero_inf_fibres (C J : ∀ i, Submodule ℂ (H i)) :
    twoPlaceZero D.prod C Set.univ J ⊓ LinearMap.ker (D.fibreValues frame hζ P a) =
      products D.prod (fun g => AtTwo C g ∧ (∀ i, g i ∈ J i) ∧
        ∃ i, ∀ r : P.Fibre i, stableSum (M := G) i r.x r.m (D.r i (g i)) = 0) := by
  rw [fibreValues, twoPlaceZero_inf_rows]
  congr 1
  funext g
  apply propext
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun i => ?_
  change (P.fibreTests K frame hζ i).classOf (a i (g i)) = 0 ↔ _
  rw [← map_zero (P.fibreTests K frame hζ i).classOf, Tests.classOf_eq_iff]
  refine forall_congr' fun r => ?_
  rw [map_zero, ← ha i]
  exact iff_of_eq (congrArg (· = 0) (P.fibre_value K frame hζ i r (a i (g i))))

end FullTestProducts
end Langlands.Stabilization.Geometric
