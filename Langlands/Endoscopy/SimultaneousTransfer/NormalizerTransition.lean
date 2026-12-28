import Langlands.Endoscopy.SimultaneousTransfer.NormalizerMatching

/-! # Normalized changes between two Levi matching charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.SourceLevi
open Langlands.GroupScheme TransitionCharacter
open scoped PointInstances
open private LeviMatching.PairAction.cancelRatio from Langlands.Endoscopy.SimultaneousTransfer.PairAction
open private TransitionAction.weight from Langlands.Endoscopy.SimultaneousTransfer.TransitionAction

universe u v w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {Y V : StableSpace F}
  (L : SourceLevi X M) (n : L.rationalNormalizer) (A : LocalMatching M Y) (a : LocalMatching M V)

/-- The root, cycle, character and volume comparisons for a single
transporter. No normalization of the auxiliary multiplier is specified. -/
structure ChartComparison where
  I : ChartIso Y.θ V.θ
  align : (L.normalizerIso n).Aligns I A.N a.N
  character : TransitionCharacter Y.S V.S I
  kernel : character.JointKernel
  compare : character.Compares A.A a.A (L.normalizerIso n).mapEquiv
  volumes : I.Volumes Y.S V.S
  volume : ∀ q (y : Regular M.α), y.val ∈ a.N.locus V.E q → y ∉ L.L.regular → L.RegularVolume n y

namespace ChartComparison
variable {L n A a} (T : L.ChartComparison n A a)

abbrev CarriesPair (x : A.N.Pairs Y.E) (y : a.N.Pairs V.E) :=
  Carries T.I (L.normalizerIso n).mapEquiv x y

theorem exists_image (x : A.N.Pairs Y.E) : ∃ y, T.CarriesPair x y := by
  have hx : A.N.Strong (Y.E.project x.val.1.val) := x.property.1
  obtain ⟨q, hq⟩ := V.E.project_surjective (T.I.map (Y.E.project x.val.1.val))
  have hq' : a.N.Strong (V.E.project q) := hq.symm ▸ (T.align.strong _).mp hx
  let y : Regular V.φ := ⟨q, V.E.regular_of_strong a.N hq'⟩
  have hp : T.I.paired Y.E V.E x.val.1 y :=
    ⟨hq.symm, A.N.target_regular Y.E.downstairs.isConnectedReductive hx⟩
  exact ⟨⟨(y, (L.normalizerIso n).map x.val.2), (T.align.locus hp _).mp x.property⟩, hp, rfl⟩

private theorem normalized : ∃ (o : T.I.fiber Y.E V.E) (c : ℂˣ), ∀ x y, T.CarriesPair x y →
    a.A.Δ y = (T.character.transition o c).weight x.val.1.val y.val.1.val *
      (X.D.ω n.val)⁻¹ * A.A.Δ x := by
  obtain ⟨o, c, anchor⟩ := T.character.exists_anchor A.A a.A (L.normalizerIso n).mapEquiv
    (X.D.ω n.val)⁻¹
  refine ⟨o, c, ?_⟩
  intro x y xy
  obtain ⟨r, z, rz, hz⟩ := anchor ⟨x, y, xy⟩
  have h := T.compare.ratio o c x y xy r z rz
  rw [← A.A.ratio, ← a.A.ratio, hz] at h
  exact mul_right_cancel (h.trans (LeviMatching.PairAction.cancelRatio _ _ _ _ _))

/-- The descended chart uses the multiplier normalized by matching factors. -/
def change : Y.Change V where
  I := T.I
  C := T.character.transition T.normalized.choose T.normalized.choose_spec.choose
  aligned := T.kernel.aligned T.volumes _ _

theorem rows : L.RowChange n A a T.change :=
  ⟨T.align, T.normalized.choose_spec.choose_spec, T.volume⟩

private theorem weight {p r : rationalPoints Y.J} {q z : rationalPoints V.J}
    (hp : (p, q) ∈ T.I.fiber Y.E V.E) (hr : (r, z) ∈ T.I.fiber Y.E V.E) :
    T.change.C.weight p q = T.character.χ (ChartIso.displacement hp hr) * T.change.C.weight r z :=
  T.character.weight_mul T.normalized.choose T.normalized.choose_spec.choose hp hr

variable (D : A.Automorphisms.{u,v}) (E : a.Automorphisms.{u,w}) (lifts : E.Lifts L)

/-- Compatibility of the chart maps and the characters on the four ordinary
fiber products. The new representative can act by inner conjugation on the source. -/
structure Square (g : D.R) (k : E.R) : Prop where
  fixed : D.action.source g = ChartIso.refl M.α ∧ D.action.scalar g = 1
  inner : k ∈ (E.weyl L lifts).ker
  chart : ∀ x, T.I.map ((D.action.chart g).map x) = (E.action.chart k).map (T.I.map x)
  characters : ∀ (p q : rationalPoints Y.J) (r s : rationalPoints V.J)
    (hpq : (p, q) ∈ (D.action.chart g).fiberGroup Y.E Y.E)
    (hpr : (p, r) ∈ T.I.fiberGroup Y.E V.E)
    (hqs : (q, s) ∈ T.I.fiberGroup Y.E V.E)
    (hrs : (r, s) ∈ (E.action.chart k).fiberGroup V.E V.E),
    T.character.χ ⟨_, hqs⟩ * (D.action.character g).χ ⟨_, hpq⟩ =
      (E.action.character k).χ ⟨_, hrs⟩ * T.character.χ ⟨_, hpr⟩

namespace Square
variable {T D E lifts} {g : D.R} {k : E.R} (S : T.Square D E lifts g k)

include S in
private theorem at_match {x y : A.N.Pairs Y.E} {r s : a.N.Pairs V.E}
    (xy : D.action.Moves g x y) (xr : T.CarriesPair x r) (ys : T.CarriesPair y s) :
    (r.val.1.val, s.val.1.val) ∈ (E.action.chart k).fiber V.E V.E ∧
    T.change.C.weight y.val.1.val s.val.1.val * (D.action.symmetry g).C.weight x.val.1.val y.val.1.val =
      (E.action.symmetry k).C.weight r.val.1.val s.val.1.val * T.change.C.weight x.val.1.val r.val.1.val := by
  have eq : x.val.2 = y.val.2 := by
    have h := xy.2
    rw [S.fixed.1, ChartIso.mapEquiv_apply, ChartIso.refl_map] at h
    exact h
  have rs : r.val.2 = s.val.2 := by rw [← xr.2, ← ys.2, eq]
  have hp : (E.action.chart k).paired V.E V.E r.val.1 s.val.1 := by
    refine ⟨?_, a.N.target_regular V.E.downstairs.isConnectedReductive r.property.1⟩
    rw [← xr.1.1, ← S.chart, xy.1.1, ys.1.1]
  refine ⟨hp.1, ?_⟩
  obtain ⟨b, hb, ht⟩ := E.exists_of_mem_ker L lifts S.inner
  let s' : a.N.Pairs V.E := ⟨(s.val.1, (E.action.source k).map r.val.2),
    ((E.action.align k).locus hp _).mp r.property⟩
  have move : E.action.Moves k r s' := ⟨hp, rfl⟩
  have delta : a.A.Δ s' = E.action.scalar k * a.A.Δ s := by
    have eval (z : a.N.Pairs V.E) :
        a.N.extend V.E a.A.Δ z.val.1 z.val.2 = (a.A.Δ z : ℂ) := by
      rw [NormData.extend, dite_eq_left z.property]
    have h := a.A.law s.val.1 s.val.1 1
      (by rw [map_one, one_mul]; exact ⟨1, TwistedSpace.conj_one _ _⟩) b s.val.2
    rw [map_one, inv_one, Units.val_one, one_mul, ← hb, ← ht, eval s, ← rs] at h
    exact Units.ext ((eval s').symm.trans h)
  have atE : (E.action.symmetry k).C.weight r.val.1.val s.val.1.val * a.A.Δ r = a.A.Δ s := by
    apply mul_left_cancel (a := E.action.scalar k)
    rw [← delta, E.action.factor move]
    change _ = (E.action.symmetry k).C.weight r.val.1.val s.val.1.val * _ * _
    ac_rfl
  have atD := D.action.factor xy
  rw [S.fixed.2, mul_one] at atD
  apply mul_right_cancel (b := (X.D.ω n.val)⁻¹)
  apply mul_right_cancel (b := A.A.Δ x)
  rw [T.rows.factor _ _ xr, T.rows.factor _ _ ys, atD] at atE
  convert atE.symm using 1 <;> ac_rfl

include S in
/-- Agreement on all simultaneous lifts follows by translating a square
of matched pairs. -/
theorem weights {p q : rationalPoints Y.J} {r s : rationalPoints V.J}
    (hpq : (p, q) ∈ (D.action.chart g).fiber Y.E Y.E)
    (hpr : (p, r) ∈ T.I.fiber Y.E V.E) (hqs : (q, s) ∈ T.I.fiber Y.E V.E)
    (hrs : (r, s) ∈ (E.action.chart k).fiber V.E V.E) :
    T.change.C.weight q s * (D.action.symmetry g).C.weight p q =
      (E.action.symmetry k).C.weight r s * T.change.C.weight p r := by
  obtain ⟨x⟩ := D.matched
  obtain ⟨y, xy⟩ := D.action.exists_image g x
  obtain ⟨u, xu⟩ := T.exists_image x
  obtain ⟨v, yv⟩ := T.exists_image y
  obtain ⟨uv, anchor⟩ := S.at_match xy xu yv
  have hc := S.characters (p * x.val.1.val⁻¹) (q * y.val.1.val⁻¹) (r * u.val.1.val⁻¹)
    (s * v.val.1.val⁻¹) (ChartIso.displacement hpq xy.lift).property
    (ChartIso.displacement hpr xu.lift).property (ChartIso.displacement hqs yv.lift).property
    (ChartIso.displacement hrs uv).property
  change T.character.χ (ChartIso.displacement hqs yv.lift) *
    (D.action.character g).χ (ChartIso.displacement hpq xy.lift) =
    (E.action.character k).χ (ChartIso.displacement hrs uv) *
    T.character.χ (ChartIso.displacement hpr xu.lift) at hc
  rw [T.weight hqs yv.lift, TransitionAction.weight D.action hpq xy.lift,
    TransitionAction.weight E.action hrs uv,
    T.weight hpr xu.lift, mul_mul_mul_comm, hc, anchor, mul_mul_mul_comm]

include S in
theorem tests (f : Y.E.testSpace Y.S.χ) :
    T.change.C.tests ((D.action.symmetry g).C.tests f) =
      (E.action.symmetry k).C.tests (T.change.C.tests f) := by
  apply Subtype.ext
  funext s
  obtain ⟨q, hqs⟩ := T.change.C.exists_lift s
  obtain ⟨p, hpq⟩ := (D.action.symmetry g).C.exists_lift q
  obtain ⟨r, hr⟩ := V.E.project_surjective (T.I.map (Y.E.project p))
  have hpr : T.change.C.base (Y.E.project p) = V.E.project r := hr.symm
  have hrs : (E.action.symmetry k).C.base (V.E.project r) = V.E.project s := by
    change (D.action.chart g).map (Y.E.project p) = Y.E.project q at hpq
    change (E.action.chart k).map (V.E.project r) = V.E.project s
    rw [hr, ← S.chart, hpq]
    exact hqs
  rw [Transition.tests_apply _ _ hqs, Transition.tests_apply _ _ hpq,
    Transition.tests_apply _ _ hrs, Transition.tests_apply _ _ hpr, ← mul_assoc, ← mul_assoc,
    ← Units.val_mul, ← Units.val_mul, S.weights hpq hpr hqs hrs]

end Square

/-- The comparison of symmetry groups only needs a lift for each
individual old symmetry. -/
theorem respects (h : ∀ g, ∃ k, T.Square D E lifts g k) :
    T.change.Respects D.symmetries E.symmetries := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := h g
  exact ⟨_, ⟨k, rfl⟩, fun f => congrArg V.tests.classOf (hk.tests f)⟩

end ChartComparison
end Langlands.Endoscopy.SimultaneousTransfer.SourceLevi
