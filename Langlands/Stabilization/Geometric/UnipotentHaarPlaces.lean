import Langlands.Stabilization.Geometric.UnipotentComponentSums
import Langlands.Stabilization.Geometric.RegularOrbitSupport
import Langlands.Stabilization.Geometric.RegularHaarAssembly

/-! # Regular place tests with the Haar measures of the stable basis -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy.SimultaneousTransfer
open MeasureTheory
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.HaarFamily

open GeometricTests OrbitalLift Ordinary.RationalTest RegularOrbit LeviMeasuredPlaces
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace
  component_group component_hausdorff component_locallyCompact place_secondCountable
  place_locallyCompact component_secondCountable

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : W.Character}
    {δ : ζ.RegularStableClass V} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (P : HaarFamily W V) (K : ArchCompact W V) (frame : V → HaarFrame.{0}) (hζ : ζ.IsUnitary)

/-- Use this family's quotient whenever available, including all arguments
arising from a stable basis with this Haar normalization. -/
def regularMeasure (i : V) {j : (G.localGroup i.val).Index}
    {x : ((G.localGroup i.val).component j).points}
    (hx : ((G.localGroup i.val).component j).StronglyRegular x) : QuotientMeasure x :=
  if h : ∃ m : QuotientMeasure x, P.LocalAt i j m then h.choose
  else (regular_measure G hx).some

def measuredPlaces : LeviMeasuredPlaces.{0,0} ζ K where
  unitary := hζ
  frame := frame
  arch w _ := Σ j, {x // ((G.localGroup (.inl w)).component j).StronglyRegular x}
  orbit w hw a := measuredArch ζ K w hw a.2.property (P.regularMeasure ⟨.inl w,hw⟩ a.2.property)
  indices v _ j := {x // ((G.localGroup (.inr v)).component j).StronglyRegular x}
  finite v hv _ a := measuredFinite G a.property (P.regularMeasure ⟨.inr v,hv⟩ a.property)

local notation "ℒ" => P.measuredPlaces K frame hζ

theorem measuredPlaces_cover : (ℒ).CoversRegular := by
  rintro ⟨w|v,hv⟩ j x hx <;> exact ⟨⟨j,x,hx⟩,rfl⟩

theorem argument_normalized (i : V) (q : ((ℒ).places.tests i).Index)
    (h : ∃ m : QuotientMeasure ((ℒ).argument i q).y, P.LocalAt i ((ℒ).argument i q).j m) :
    P.LocalAt i ((ℒ).argument i q).j ((ℒ).argument i q).m := by
  rcases i with ⟨w|v,hv⟩ <;> rcases q with ⟨j,x,hx⟩
  · change P.LocalAt ⟨.inl w,hv⟩ j (P.regularMeasure ⟨.inl w,hv⟩ hx)
    change ∃ m : QuotientMeasure x, P.LocalAt ⟨.inl w,hv⟩ j m at h
    rw [regularMeasure,dite_eq_left h]
    exact h.choose_spec
  · change P.LocalAt ⟨.inr v,hv⟩ j (P.regularMeasure ⟨.inr v,hv⟩ hx)
    change ∃ m : QuotientMeasure x, P.LocalAt ⟨.inr v,hv⟩ j m at h
    rw [regularMeasure,dite_eq_left h]
    exact h.choose_spec

variable {P K frame hζ} {N : D.RegularNormalization} (hw : P.OnLifts N)
variable (A : (P.measuredPlaces K frame hζ).FactorChoice δ)

include hw in
theorem factor_normalized (i : V) (t : ↥(RegularOrbit.factors δ i)) :
    let a := (ℒ).argument i (A.index i t)
    P.LocalAt i a.j a.m := by
  apply argument_normalized
  obtain ⟨c,hc,ht⟩ := Finset.mem_image.mp t.property
  let o : ↥δ.orbits := ⟨c,hc⟩
  have he : t = project δ o i := Subtype.ext ht.symm
  rw [he]
  exact P.exists_local (P.on_transported N hw A (factorEquiv δ T.arch o)) i

include hw in
theorem product_normalized (ha : A.Coherent) (o : ↥δ.orbits) :
    P.At ((A.productLifts T.arch ha).measure o) := by
  let q := A.indices (project δ o)
  let n := (ℒ).measures q (A.argument T.arch (factorEquiv δ T.arch o)).property
  exact (at_iff T.arch _ n (fun i => factor_normalized hw A i (project δ o i))).mpr rfl

include hw in
theorem regular_sum (ha : A.Coherent) :
    ∃ r : ℂˣ, ∀ (f : (ℒ).fullSpace) (J : (ℒ).JointTest f) (hf : (ℒ).restrictHeight f ∈ T.space),
      ∑ p, (J.integrals A).product p = (r : ℂ) * D.regularStableSum δ ⟨_,hf⟩ := by
  obtain ⟨a,ha'⟩ := N.orbitalRatio δ
  let U := A.productLifts T.arch ha
  let r := (ζ.onPlaces V ((N.lifts δ).centralOffset⁻¹ * U.centralOffset))⁻¹ * a
  have hr (o : ↥δ.orbits) : D.OrbitalRatio o.val (U.measure o) r :=
    ratio_at_offset (L := N.lifts δ) (L' := U) o (hw δ o) (product_normalized hw A ha o) (ha' o)
  refine ⟨r,?_⟩
  intro f J hf
  rw [← J.integral_sum A ha hf,DistributionBasis.regularStableSum,LinearMap.sum_apply,
    ← Finset.sum_attach δ.orbits,Finset.attach_eq_univ,Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => (hr o).value_eq _

include hw in
theorem stable_sum (ha : A.Coherent) {f g : (ℒ).fullSpace} (J : (ℒ).JointTest f)
    (J' : (ℒ).JointTest g) (hf : (ℒ).restrictHeight f ∈ T.space) (hg : (ℒ).restrictHeight g ∈ T.space)
    (e : Equiv.Perm ↥(N.lifts δ).represented)
    (hm : ∀ i, ((J.onPiece T.arch i.val).integrals A).Match
      ((J'.onPiece T.arch (e i).val).integrals A)) :
    D.regularStableSum δ ⟨_,hf⟩ = D.regularStableSum δ ⟨_,hg⟩ := by
  obtain ⟨r,hr⟩ := regular_sum hw A ha
  apply mul_left_cancel₀ (Units.ne_zero r)
  rw [← hr f J hf,← hr g J' hg,← J.sum_onPieces T.arch (N.lifts δ) A,
    ← J'.sum_onPieces T.arch (N.lifts δ) A]
  exact Fintype.sum_equiv e _ _ fun i => (hm i).sum_eq

end Langlands.Stabilization.Geometric.HaarFamily
