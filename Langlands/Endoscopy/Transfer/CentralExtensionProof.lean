import Langlands.Endoscopy.Transfer.CentralExtension
import Langlands.Endoscopy.SimultaneousTransfer.NormDensityProof
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal

/-! # Matching on a subset with dense interior -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer GeometricTransfer
open CentralTranslation (regular)
open scoped SimultaneousTransfer.PointInstances

universe u v

namespace CentralApproach
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y V : StableSpace F}

private theorem localStable (Y : StableSpace F) : StableLocal Y :=
  stableLocal Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s

private theorem denseRows (A : LocalMatching X Y) : Dense (interior (A.N.rows Y.E)) :=
  NormData.rows_dense Y.E (normDensity X.G Y.H X.α Y.θ A.N X.D.reductive X.D.finiteOrder
    Y.E.downstairs Y.E.innerDown)

omit [CharZero F] in
private theorem regular_of_conj (Y : StableSpace F) (g p : rationalPoints Y.J)
    (h : Nonempty (RegularModel Y.φ ((rationalTwist Y.φ).conj g p))) :
    Nonempty (RegularModel Y.φ p) := by
  obtain ⟨m⟩ := h
  have red := Y.E.upstairs.isConnectedReductive
  have c : geometricConjugate Y.φ p ((rationalTwist Y.φ).conj g p) :=
    (StableRepresentatives.geometricConjugate_iff Y.φ p _).mpr
      ⟨_, (StableRepresentatives.conj_ext Y.φ g p).symm⟩
  exact StableRepresentatives.regular_of_geometric red m
    (StableRepresentatives.full_torus red Y.E.innerUp m) c.symm

private theorem denseAmbient (B : LocalMatching X Y) (W : TargetLevi Y V) :
    Dense (interior (W.W.ambientRows B.N)) := by
  let : Smooth V.H.X.hom := V.E.downstairs.isConnectedReductive.smooth
  -- Pull back the open parts of both ambient conditions before restricting to regular points.
  let R := {p : rationalPoints Y.J | Nonempty (RegularModel Y.φ p)}
  have dUp := W.W.up.dense_pull Y.E.innerUp V.E.upstairs.isConnectedReductive V.E.innerUp
    (TransitionDensity.dense_regular Y.E.upstairs.isConnectedReductive Y.E.innerUp)
    (regular_of_conj Y)
  have oUp : IsOpen (W.W.up.chart.j ⁻¹' interior R) :=
    isOpen_interior.preimage W.W.up.chart.continuous_j
  have dDown := W.W.down.dense_pull Y.E.innerDown V.E.downstairs.isConnectedReductive
    V.E.innerDown (normDensity X.G Y.H X.α Y.θ B.N X.D.reductive X.D.finiteOrder
      Y.E.downstairs Y.E.innerDown) B.N.strong_conj
  have oDown : IsOpen (V.E.project ⁻¹' (W.W.down.chart.j ⁻¹' interior B.N.strongLocus)) :=
    (isOpen_interior.preimage W.W.down.chart.continuous_j).preimage V.E.continuous_project
  have d := dUp.inter_of_isOpen_left (dDown.preimage V.E.isOpenMap_project) oUp
  have dr : DenseRange (Subtype.val : Regular V.φ → rationalPoints V.J) :=
    denseRange_subtype_val.mpr ((TransitionDensity.dense_regular
      V.E.upstairs.isConnectedReductive V.E.innerUp).mono interior_subset)
  have di := (d.mono (dr.subset_closure_image_preimage_of_isOpen (oUp.inter oDown))).of_closure
  have hi : Topology.IsInducing (Subtype.val : Regular V.φ → rationalPoints V.J) := ⟨rfl⟩
  refine (hi.dense_iff.mpr (fun p => di p.val)).mono
    (interior_maximal ?_ ((oUp.inter oDown).preimage continuous_subtype_val))
  rintro p ⟨hu, hd⟩
  refine ⟨show W.W.up.chart.j p.val ∈ R from interior_subset hu, ?_⟩
  change Y.E.project (W.W.up.chart.j p.val) ∈ B.N.strongLocus
  rw [W.W.project]
  exact interior_subset hd

private theorem denseCommon {B : LocalMatching X Y} (D : RelevantLevi B V) :
    Dense (interior (D.target.W.commonRows B.N D.lower.N)) := by
  change Dense (interior (D.lower.N.rows V.E ∩ D.target.W.ambientRows B.N))
  rw [interior_inter]
  exact (denseRows D.lower).inter_of_isOpen_left (denseAmbient B D.target) isOpen_interior

omit [CharZero F] in
private theorem smallTarget (Y : StableSpace F) (p : Regular Y.φ) :
    Tendsto (fun w : centralPoints Y.J => regular Y.φ w p) (𝓝 1) (𝓝 p) := by
  have h : Continuous (fun w : centralPoints Y.J => regular Y.φ w p) :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  have e : regular Y.φ 1 p = p := Subtype.ext (one_mul p.val)
  simpa only [e] using h.tendsto 1

omit [CharZero F] in
private theorem smallSource (X : SourceSpace F) (f : X.tests.Test) :
    ∀ᶠ z : centralPoints X.G in 𝓝 1, CentralTranslation.source X z f = f := by
  have h := eventually_forall_mul_eq f.locallyConstant f.hasCompactSupport
  have l : Tendsto (fun z : centralPoints X.G => z.val) (𝓝 1) (𝓝 (1 : rationalPoints X.G)) :=
    continuous_subtype_val.tendsto 1
  filter_upwards [l.eventually h] with z hz
  ext x
  exact hz x

private theorem recover (cn : CentralNorm.CentralNormStatement.{u,u})
    (B : LocalMatching X Y) (f : X.tests.Test) (g : Y.tests.Test)
    {U : Set (Regular Y.φ)} (du : Dense (interior U)) (h : CentralApproach B U)
    (eq : ∀ p : B.N.rows Y.E, p.val ∈ U → Y.tests.orbital p.val g = B.rows.row p f)
    (p : B.N.rows Y.E) : Y.tests.orbital p.val g = B.rows.row p f := by
  by_cases hp : p.val ∈ U
  · exact eq p hp
  let S : Set (Regular Y.φ) := {x | Y.tests.orbital x g = Y.tests.orbital p.val g}
  have ho : IsOpen S := (localStable Y g).isOpen_fiber _
  have hd := du.inter_of_isOpen_left (denseRows B) isOpen_interior
  obtain ⟨q, hq, hu, hr⟩ := dense_iff_inter_open.mp hd S ho ⟨p.val, rfl⟩
  let r : B.N.rows Y.E := ⟨q, interior_subset hr⟩
  have hs : ∀ᶠ w : centralPoints Y.J in 𝓝 1, regular Y.φ w p.val ∈ S ∧
      regular Y.φ w q ∈ S ∩ interior U :=
    ((smallTarget Y p.val).eventually (ho.mem_nhds rfl)).and
      ((smallTarget Y q).eventually ((ho.inter isOpen_interior).mem_nhds ⟨hq, hu⟩))
  obtain ⟨z, hz, w, ⟨hw, hwq, hwu⟩, hin, linked, meas, rel⟩ :=
    h p.val p.property hp _ (smallSource X f) _ hs
  have c := (cn.2.2.1 B z w linked).mp rel
  -- The same unit multiplies both rows, even if their common value is zero.
  have same : B.rows.row (c.row p) f = B.rows.row (c.row r) f := by
    calc
      _ = Y.tests.orbital (regular Y.φ w p.val) g := (eq (c.row p) hin).symm
      _ = Y.tests.orbital p.val g := hw
      _ = Y.tests.orbital (regular Y.φ w q) g := Eq.symm hwq
      _ = _ := eq (c.row r) (interior_subset hwu)
  have scaled := (c.row_apply meas p f).symm.trans (same.trans (c.row_apply meas r f))
  have unscaled := mul_left_cancel₀ c.scalar.ne_zero scaled
  change CentralTranslation.source X z f = f at hz
  rw [hz] at unscaled
  calc
    _ = Y.tests.orbital q g := Eq.symm hq
    _ = B.rows.row r f := eq r (interior_subset hu)
    _ = B.rows.row p f := unscaled.symm

private theorem detect (conv : MatchingStatement.{u}) (cn : CentralNorm.CentralNormStatement.{u,u})
    (B : LocalMatching X Y) (f : X.tests.Test) (g : Y.tests.Test)
    (U : Set (Regular Y.φ)) (du : Dense (interior U)) (h : CentralApproach B U) :
    Matches B.A f g ↔ ∀ p : B.N.rows Y.E, p.val ∈ U →
      Y.tests.orbital p.val g = (B.A.matching X.d Y.s B.reps).row p f := by
  have comparison := (conv X.G Y.H Y.J X.α Y.θ Y.φ B.N X.D Y.E Y.S B.A B.measures).2.2 X.d Y.s
  refine ⟨fun m p _ => ((comparison B.reps).2.1 f g).mp m p, fun eq => ?_⟩
  let R := fun p => NormData.consistent (B.reps p)
  refine ((comparison R).2.1 f g).mpr (recover cn B f g du h ?_)
  intro p hp
  let T := Y.S.representatives p.val
  exact (eq p hp).trans (((comparison B.reps).1 p (B.reps p) T f g).2.trans
    ((comparison R).1 p (B.reps p) T f g).2.symm)

end CentralApproach

open CentralApproach in
/-- Test matching by central translation and restrict a matching pair to Levi occurrences. -/
theorem centralExtension : CentralExtensionStatement.{u,v} := by
  intro conv cn ct F _ _ _ _ _ X Y B f g
  refine ⟨detect conv cn B f g, fun V matched => ?_⟩
  obtain ⟨each, family, empty⟩ := ct X Y V B f g matched
  have restriction (D : RelevantLevi B V) :
      Matches D.lower.A (sourceConstant D.source f) (targetConstant D.target g) ↔
        D.hasTransfer f ∨ CentralApproach D.lower (D.target.W.commonRows B.N D.lower.N) := by
    refine ⟨fun m => Or.inl ⟨_, m⟩, ?_⟩
    rintro (existsTest | perturb)
    · exact ((each D).2 ((denseCommon D).mono interior_subset) (localStable V)).mp existsTest
    · refine (detect conv cn D.lower _ _ _ (denseCommon D) perturb).mpr ?_
      exact fun p hp => (each D).1 p.val hp
  refine ⟨fun D => ⟨denseCommon D, restriction D⟩, ?_, ?_⟩
  · intro I s D w h
    refine family I s D w (localStable V) (fun i _ => (denseCommon _).mono interior_subset) ?_
    exact fun i hi => ⟨_, (restriction (D i)).mpr (h i hi)⟩
  · intro W he
    exact (empty W he).2 ((denseAmbient B W).mono interior_subset) (localStable V)

end Langlands.Endoscopy.Transfer
