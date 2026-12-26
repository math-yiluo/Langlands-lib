import Langlands.Endoscopy.SimultaneousTransfer.OrbitFactors
import Langlands.Endoscopy.SimultaneousTransfer.RegularFiber
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance

/-! # Moving matching equations before constructing transfer -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances

universe u w z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace LocalMatching
variable {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y)

omit [CharZero F] in
theorem row_symmetry (s : Symmetry Y) (h : Transition.Normalization A.A A.A s.C s.I)
    (p q : A.N.rows Y.E) (hp : s.I.paired Y.E Y.E p.val q.val) (f : X.tests.Test) :
    A.rows.row q f = (s.C.weight p.val.val q.val.val : ℂ) * A.rows.row p f := by
  let o := fun i : Regular X.α => X.tests.orbital i
  change Finsupp.linearCombination ℂ o (A.A.coeff q.val (NormData.consistent (A.reps q))) f = _
  rw [h.coeff hp q.property (A.reps p) (A.reps q), map_smul, LinearMap.smul_apply]
  rfl

theorem row_translate (p q : A.N.rows Y.E) (c : rationalPoints Y.E.C.toGrp)
    (h : geometricConjugate Y.φ (Y.E.includeCenter c * p.val.val) q.val.val) (f : X.tests.Test) :
    A.rows.row q f = ((Y.S.χ c)⁻¹ : ℂˣ).val * A.rows.row p f :=
  DFunLike.congr_fun (matchingCovariance orbitalCharacter X.G Y.H Y.J X.α Y.θ Y.φ
    A.N X.D Y.E Y.S A.A A.measures X.d Y.s (fun d => NormData.consistent (A.reps d))
    (fun d => NormData.consistent (A.reps d)) p q c h) f
end LocalMatching

namespace LocalFamily
variable {Z : LocalFamily.{u,w} F} (laws : DescentLaws.{u}) (compat : Z.Compatible)

/-- Agreement of a source test with a tuple of stable classes on one row. -/
def rowEquation (f : Z.X.tests.Test) (y : (Z.diagram laws).Elliptic) (j : Z.RowIndex) : Prop :=
  (Z.main j.1).rows.row j.2 f = (Z.upper j.1).tests.eval j.2.val (y j.1)

include compat in
theorem RowMove.equation {j k : Z.RowIndex} (h : Z.RowMove j k) (f : Z.X.tests.Test)
    (y : (Z.diagram laws).Elliptic) (hy : Z.topFixed laws y) :
    Z.rowEquation laws f y j ↔ Z.rowEquation laws f y k := by
  obtain ⟨e, p, q, rfl, rfl, r, c, hp, hq⟩ := h
  let Y := Z.upper e
  let A := Z.main e
  have hc : Y.E.project (Y.E.includeCenter c) = 1 := by
    change Y.E.includeCenter c ∈ Y.E.project.ker
    rw [Y.S.action.kernel]
    exact ⟨c, rfl⟩
  have hg := Y.E.geometric_project hq
  rw [map_mul, hc, one_mul] at hg
  have hr : r ∈ A.N.rows Y.E := A.N.strong_geometric hg.symm q.property
  change A.rows.row p f = Y.tests.eval p.val (y e) ↔ A.rows.row q f = Y.tests.eval q.val (y e)
  rw [A.row_translate ⟨r, hr⟩ q c hq f,
    Stable.eval_covariance Y.s laws.covariance Y.coherent r q.val c hq (y e),
    mul_right_inj' (Units.ne_zero _)]
  rcases hp with rfl | ⟨s, hs, hpr⟩
  · rfl
  · have ev := s.eval laws p.val r hpr (y e)
    have fixed : s.action laws (y e) = y e := hy e _ ⟨s, hs, rfl⟩
    rw [fixed] at ev
    rw [A.row_symmetry s (compat.top e s hs) p ⟨r, hr⟩ hpr f, ev, mul_right_inj' (Units.ne_zero _)]

include compat in
theorem equation_of_orbit {j k : Z.RowIndex} (h : Z.rowOrbit j = Z.rowOrbit k)
    (f : Z.X.tests.Test) (y : (Z.diagram laws).Elliptic) (hy : Z.topFixed laws y)
    (eq : Z.rowEquation laws f y j) : Z.rowEquation laws f y k := by
  let P : Quot Z.RowMove → Prop := Quot.lift (Z.rowEquation laws f y)
    fun _ _ m => propext (RowMove.equation laws compat m f y hy)
  exact Eq.mp (congrArg P h) eq

include laws compat in
theorem RegularBlock.distinct_orbits (B : Z.RegularBlock) : Set.InjOn Z.rowOrbit ↑B.chosen := by
  classical
  intro j hj k hk h
  by_contra hne
  have I : RegularLaws.{u} := ⟨matchingSum, semisimpleOrbitProper, orbitalInterpolation⟩
  obtain ⟨f, _, val⟩ := B.prescribe I Set.univ isOpen_univ (fun _ => Set.mem_univ _)
    (fun i => if i.val = k then 1 else 0)
  have hz : Z.topFixed laws 0 := fun _ => Submodule.zero_mem _
  have zero (i : Z.RowIndex) : Z.rowEquation laws f 0 i ↔ (Z.main i.1).rows.row i.2 f = 0 := by
    change _ = (Z.upper i.1).tests.eval i.2.val 0 ↔ _
    rw [map_zero]
  have he := equation_of_orbit laws compat h f 0 hz
    ((zero j).mpr ((val ⟨j, hj⟩).trans (ite_eq_right hne)))
  exact one_ne_zero (((val ⟨k, hk⟩).trans (ite_eq_left rfl)).symm.trans ((zero k).mp he))

namespace ClassChart
variable {T : Type z} [TopologicalSpace T] {C : Z.ClassChart T} {a : T}

/-- Forward realization is needed for just the test being interpolated,
and only in a neighborhood of this parameter. -/
def realizedNear (C : Z.ClassChart T) (a : T) (f : Z.X.tests.Test) : Prop :=
  ∀ e, ∃ g : (Z.upper e).tests.Test, ∀ᶠ t in 𝓝 a, ∀ p : (Z.main e).N.rows (Z.upper e).E,
    (C.parameters e).value p = t → (Z.upper e).tests.orbital p.val g = (Z.main e).rows.row p f

include compat in
theorem RegularFiber.agree_test [T2Space T] (S : C.RegularFiber a)
    (f : Z.X.tests.Test) (hf : C.realizedNear a f) (y : (Z.diagram laws).Elliptic)
    (hy : Z.topFixed laws y) (eq : ∀ j : ↥S.block.chosen, Z.rowEquation laws f y j.val) :
    ∀ᶠ t in 𝓝 a, ∀ k : Z.RowIndex, C.value laws k = t → Z.rowEquation laws f y k := by
  have near (e : Z.Ell) : ∀ᶠ t in 𝓝 a, ∀ p : (Z.main e).N.rows (Z.upper e).E,
      (C.parameters e).value p = t → Z.rowEquation laws f y ⟨e, p⟩ := by
    let Y := Z.upper e
    obtain ⟨g, hg⟩ := hf e
    let v : Y.tests.Q := y e
    have hv := Y.zero_near (Y.tests.classOf g - v) (C.parameters e).target a
    have van : ∀ᶠ t in 𝓝 a, ∀ q : Regular Y.φ,
        C.target e (Y.E.project q.val) = t → Y.tests.eval q (Y.tests.classOf g - v) = 0 := by
      apply hv
      intro z hz
      obtain ⟨p, hp, j, hj⟩ := S.cover e z hz
      refine ⟨p.val, hp, ?_⟩
      rw [map_sub, sub_eq_zero]
      exact (hg.self_of_nhds p ((congrArg (C.target e) hp).trans hz)).trans
        (equation_of_orbit laws compat hj f y hy (eq j))
    filter_upwards [van, hg] with t ht he
    intro p hp
    have h := ht p.val hp
    rw [map_sub, sub_eq_zero] at h
    exact (he p hp).symm.trans h
  filter_upwards [eventually_all.mpr near] with t ht
  exact fun k hk => ht k.1 k.2 hk

end ClassChart
end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
