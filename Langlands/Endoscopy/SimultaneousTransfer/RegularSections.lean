import Langlands.Endoscopy.SimultaneousTransfer.RegularTests
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.RegularBlock
import Langlands.Endoscopy.SimultaneousTransfer.ClassCutoff
import Langlands.Endoscopy.SimultaneousTransfer.LocalImage
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}

/-- Inputs to regular interpolation independent of the chosen row. -/
structure RegularLaws : Prop where
  matching : MatchingSumStatement.{u}
  proper : SemisimpleOrbitProperStatement.{u}
  interpolate : OrbitalInterpolationStatement.{u}

theorem RegularBlock.prescribe (B : Z.RegularBlock) (laws : RegularLaws.{u})
    (U : Set (rationalPoints Z.X.G)) (ho : IsOpen U)
    (hu : ∀ i : ↥(Z.representatives B.base).reps, i.val.val ∈ U) (b : ↥B.chosen → ℂ) :
    ∃ f : SchwartzBruhat (rationalPoints Z.X.G), Function.support f ⊆ U ∧
      ∀ j : ↥B.chosen, (Z.main j.val.1).rows.row j.val.2 f = b j := by
  let A := Z.main B.base.1
  let R := Z.representatives B.base
  have kernel := (laws.matching orbitalCharacter centralizerIndex _ _ _ _ _ _ _ _ _ _ A.A
    A.measures Z.X.d (Z.Y (Z.top B.base.1)).s A.reps B.base.2 0).1
  obtain ⟨f, hf, val⟩ := laws.interpolate Z.X.D Z.X.d R.reps R.classes.separates
    (fun i => laws.proper _ Z.X.D.reductive _ Z.X.D.finiteOrder _
      (Z.X.D.model i.val).toSemisimpleModel (Z.X.D.le i.val))
    (fun i => kernel _ (R.classes.mem i)) (fun i => Z.X.D.discriminant_ne_zero i.val)
    U ho hu (B.matrix.equiv.symm b)
  refine ⟨f, hf, fun j => ?_⟩
  exact (B.forward j f).trans ((congrArg (fun a => B.matrix.equiv a j) (funext val)).trans
    (congrFun (B.matrix.equiv.apply_symm_apply b) j))

variable (Z) (laws : DescentLaws.{u})

/-- A transition in one datum followed by a central translate and stable conjugacy. -/
def follows (i k : Z.RowIndex) : Prop :=
  ∃ (e : Z.Ell) (p q : (Z.main e).N.rows (Z.upper e).E),
    i = ⟨e, p⟩ ∧ k = ⟨e, q⟩ ∧ ∃ c ∈ (Z.sym (Z.top e)).members,
      ∃ (r : Regular (Z.upper e).φ) (z : rationalPoints (Z.upper e).E.C.toGrp),
        c.I.paired (Z.upper e).E (Z.upper e).E p.val r ∧
        geometricConjugate (Z.upper e).φ ((Z.upper e).E.includeCenter z * r.val) q.val.val

/-- Fixed by all top symmetries. -/
def topFixed (y : (Z.diagram laws).Elliptic) : Prop :=
  ∀ e, y e ∈ (Z.diagram laws).fixed (Z.top e)

theorem transfer_fixed (R : RowLaws.{u}) (compat : Z.Compatible) (top : Z.TopExists)
    (x : Z.X.tests.Q) : Z.topFixed R.toDescentLaws (Z.transfer R.toDescentLaws top x) := by
  rintro e _ ⟨c, hc, rfl⟩
  have r := (Z.main e).top R c (compat.top e c hc)
  have tr := Z.transfers R.toDescentLaws top e
  exact LinearMap.congr_fun (rowRestriction.1 _ _ _ _ _ _ _ _ r _ _ tr tr) x

theorem follows_eq {i k : Z.RowIndex} (h : Z.follows i k)
    (x y : (Z.diagram laws).Elliptic) (hx : Z.topFixed laws x) (hy : Z.topFixed laws y)
    (eq : (Z.diagram laws).regularEval (Z.rows laws) i x =
      (Z.diagram laws).regularEval (Z.rows laws) i y) :
    (Z.diagram laws).regularEval (Z.rows laws) k x =
      (Z.diagram laws).regularEval (Z.rows laws) k y := by
  obtain ⟨e, p, q, rfl, rfl, c, hc, r, z, hpr, hrq⟩ := h
  have ev (v : (Z.diagram laws).Elliptic) (hv : Z.topFixed laws v) := by
    have e1 := c.eval laws p.val r hpr (v e)
    have fixed : c.action laws (v e) = v e := hv e _ ⟨c, hc, rfl⟩
    rw [fixed] at e1
    have e2 := Stable.eval_covariance (Z.upper e).s laws.covariance (Z.upper e).coherent r q.val z hrq (v e)
    exact e2.trans (congrArg (fun t : ℂ => ((↑((Z.upper e).S.χ z)⁻¹ : ℂ) * t)) e1)
  change (Z.upper e).tests.eval p.val (x e) = (Z.upper e).tests.eval p.val (y e) at eq
  change (Z.upper e).tests.eval q.val (x e) = (Z.upper e).tests.eval q.val (y e)
  rw [ev x hx, ev y hy, eq]

variable {Z} {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T)

/-- Continuous local representatives through a finite regular block. The
coverage condition is imposed only near the base parameter. -/
structure RegularSections (a : T) (U : Set (rationalPoints Z.X.G)) where
  block : Z.RegularBlock
  inside : ∀ i : ↥(Z.representatives block.base).reps, i.val.val ∈ U
  point : ∀ j : ↥block.chosen, T → (Z.main j.val.1).N.rows (Z.upper j.val.1).E
  center : ∀ j, point j a = j.val.2
  cont : ∀ j, ContinuousAt (fun t => (point j t).val) a
  cover : ∀ᶠ t in 𝓝 a, ∀ k : Z.RowIndex, C.value laws k = t →
    ∃ j : ↥block.chosen, Z.follows ⟨j.val.1, point j t⟩ k

namespace RegularSections
variable {C laws} {a : T} {U : Set (rationalPoints Z.X.G)} (P : RegularSections laws C a U)

def row (j : ↥P.block.chosen) (t : T) : Z.RowIndex := ⟨j.val.1, P.point j t⟩

theorem constant (y : (Z.diagram laws).Elliptic) (j : ↥P.block.chosen) :
    ∀ᶠ t in 𝓝 a, (Z.diagram laws).regularEval (Z.rows laws) (P.row j t) y =
      (Z.diagram laws).regularEval (Z.rows laws) j.val y := by
  let Y := Z.upper j.val.1
  obtain ⟨f, hf⟩ := Y.tests.kernel.mkQ_surjective (y j.val.1)
  have lc := laws.locallyConstant Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s f
  have h := (P.cont j).tendsto.eventually (lc.eventually_eq (P.point j a).val)
  rw [P.center j] at h
  change ∀ᶠ t in 𝓝 a, Y.tests.eval (P.point j t).val (y j.val.1) =
    Y.tests.eval j.val.2.val (y j.val.1)
  rw [← hf]
  exact h

theorem agree (x y : (Z.diagram laws).Elliptic) (hx : Z.topFixed laws x)
    (hy : Z.topFixed laws y)
    (matchAt : ∀ j : ↥P.block.chosen, (Z.diagram laws).regularEval (Z.rows laws) j.val x =
      (Z.diagram laws).regularEval (Z.rows laws) j.val y) :
    ∀ᶠ t in 𝓝 a, ∀ k : Z.RowIndex, C.value laws k = t →
      (Z.diagram laws).regularEval (Z.rows laws) k x =
        (Z.diagram laws).regularEval (Z.rows laws) k y := by
  filter_upwards [P.cover, eventually_all.mpr (P.constant x),
    eventually_all.mpr (P.constant y)] with t cover cx cy
  intro k hk
  obtain ⟨j, h⟩ := cover k hk
  exact Z.follows_eq laws h x y hx hy ((cx j).trans ((matchAt j).trans (cy j).symm))

end RegularSections

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
