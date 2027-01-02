import Langlands.Stabilization.Geometric.UnipotentFiniteLeviChart
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer

/-! # Canonical stabilizer transport for ordinary Levi coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj PointInstances
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit.FiniteLeviChart

variable {F : Type} [Field F] [NumberField F] {w : FinitePlace F}
    {C A : LocalTestData (.inr w)} {j : C.I} {l : A.I}

private local instance valuation (w : FinitePlace F) : ValuativeRel (AtPlace F (.inr w)) :=
  FiniteCompletion.valuativeRel w
private local instance nonarch (w : FinitePlace F) : IsNonarchimedeanLocalField (AtPlace F (.inr w)) :=
  FiniteCompletion.isNonarchimedeanLocalField w
private local instance affine {k : Type} [Field k] [CharZero k] (U : Component k) :
    IsAffine U.G.X.left := by
  let := U.reductive.isAffineHom
  exact isAffine_of_isAffineHom U.G.X.hom
private local instance finiteType {k : Type} [Field k] [CharZero k] (U : Component k) :
    LocallyOfFiniteType U.G.X.hom := by
  let := U.reductive.smooth
  infer_instance

attribute [local instance] Component.pointTopology pointMeasurable
private local instance pointsBorel (U : Component (AtPlace F (.inr w))) : BorelSpace U.points :=
  ⟨rfl⟩

variable (L : LeviCoordinates (Iso.refl (A.C l).G) (Iso.refl (C.C j).G))
    (hz : L.z = 1) {p : C.Reg j} {r : A.Reg l}
    (hr : L.chart.j p.val = r.val)
    (hm : Nonempty (RegularModel (Iso.refl (C.C j).G) p.val))
    (hg : Nonempty (RegularModel (Iso.refl (A.C l).G) r.val))

private theorem stabilizer_eq (p : C.Reg j) : C.stabilizer j p =
    (rationalTwist (Iso.refl (C.C j).G)).centralizer p.val := by
  ext g
  change g⁻¹ * p.val * g = p.val ↔
    g⁻¹ * p.val * (rationalPoints.mapEquiv (Iso.refl (C.C j).G) g) = p.val
  simp [rationalPoints.mapEquiv_apply,rationalPoints.map_apply]

include hr hm hg in
theorem map_stabilizer :
    (C.stabilizer j p).map L.chart.i.toMonoidHom = A.stabilizer l r := by
  rw [stabilizer_eq,stabilizer_eq,← hr]
  exact L.centralizer_map_eq ⟨⟨p.val,hm⟩,show Nonempty
    (RegularModel (Iso.refl (A.C l).G) (L.chart.j p.val)) from hr.symm ▸ hg⟩

include hz in
private theorem continuous_of_inclusion {X : Type} [TopologicalSpace X]
    (f : X → (C.C j).points) (hf : Continuous (fun x => L.chart.i (f x))) : Continuous f := by
  suffices h : Continuous (fun x => (f x,(1 : L.chart.U))) from h.fst
  apply L.chart.product.isEmbedding.isInducing.continuous_iff.mpr
  simpa only [Function.comp_def,Subgroup.coe_one,TwistedSpace.right_one,L.origin,hz,mul_one]
    using hf

/-- The Levi inclusion identifies the full ordinary stabilizers as topological groups. -/
def stabilizerIso (hz : L.z = 1) (hr : L.chart.j p.val = r.val)
    (hm : Nonempty (RegularModel (Iso.refl (C.C j).G) p.val))
    (hg : Nonempty (RegularModel (Iso.refl (A.C l).G) r.val)) :
    C.stabilizer j p ≃ₜ* A.stabilizer l r := by
  let e := (Subgroup.equivMapOfInjective (C.stabilizer j p) L.chart.i.toMonoidHom
    L.chart.inj).trans (MulEquiv.subgroupCongr (map_stabilizer L hr hm hg))
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact (L.chart.i.continuous.comp continuous_subtype_val).subtype_mk _
  · suffices h : Continuous (fun x => (e.symm x).val) from h.subtype_mk _
    apply continuous_of_inclusion L hz
    change Continuous (fun x => (e (e.symm x)).val)
    simpa using (continuous_subtype_val : Continuous (fun x : A.stabilizer l r => x.val))

include hz hr hm hg in
theorem stabilizerIso_apply (x : C.stabilizer j p) :
    (stabilizerIso L hz hr hm hg x).val = L.chart.i x.val := rfl

variable (dk : Measure (A.K l)) [dk.IsHaarMeasure]
    (c : C.OrbitalInputs) (a : A.OrbitalInputs)

/-- Haar disintegration on the component, independent of the chosen regular point. -/
def Iwasawa (hz : L.z = 1) (dk : Measure (A.K l)) [dk.IsHaarMeasure]
    (c : C.OrbitalInputs) (a : A.OrbitalInputs) : Prop :=
  let P := parabolic L hz dk
  a.measures.dg l = ((c.measures.dg j).prod (P.du.prod P.dk)).map
    (fun q : (C.C j).points × P.Fibre => P.i q.1 * P.uk q.2)

/-- The centralizer normalization compares only the chosen Haar measures
under the canonical isomorphism. -/
def SameHaar (hz : L.z = 1) (hr : L.chart.j p.val = r.val)
    (hm : Nonempty (RegularModel (Iso.refl (C.C j).G) p.val))
    (hg : Nonempty (RegularModel (Iso.refl (A.C l).G) r.val))
    (c : C.OrbitalInputs) (a : A.OrbitalInputs) : Prop :=
  (c.measures.orbit j p).dh.map (stabilizerIso L hz hr hm hg) = (a.measures.orbit l r).dh

def common (hi : Iwasawa L hz dk c a) (hs : SameHaar L hz hr hm hg c a) :
    (parabolic L hz dk).Common c a p r where
  image := by rw [L.origin,hz,mul_one] at hr; exact hr
  iwasawa := hi
  iso := stabilizerIso L hz hr hm hg
  inclusion := stabilizerIso_apply L hz hr hm hg
  preserving := ⟨(stabilizerIso L hz hr hm hg).continuous.measurable,hs⟩

theorem common_iff :
    Nonempty ((parabolic L hz dk).Common c a p r) ↔
      Iwasawa L hz dk c a ∧ SameHaar L hz hr hm hg c a := by
  constructor
  · rintro ⟨H⟩
    refine ⟨H.iwasawa,?_⟩
    have he : stabilizerIso L hz hr hm hg = H.iso := by
      apply ContinuousMulEquiv.ext
      exact fun x => Subtype.ext (H.inclusion x).symm
    unfold SameHaar
    rw [he]
    exact H.preserving.map_eq
  · rintro ⟨hi,hs⟩
    exact ⟨common L hz hr hm hg dk c a hi hs⟩

end Langlands.Stabilization.Geometric.RegularOrbit.FiniteLeviChart
