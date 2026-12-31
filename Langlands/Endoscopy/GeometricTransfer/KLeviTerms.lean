import Langlands.Endoscopy.GeometricTransfer.KLeviComparison
import Langlands.Endoscopy.GeometricTransfer.ArchLevi
import Langlands.Endoscopy.GeometricTransfer.KLeviDescent

/-! # Continuous restriction of K-space orbital quotients in parabolic charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean KDiagram
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

namespace Component
variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} {β : M ≅ M}
  (c : Component α) (d : Component β)

/-- Continuous test integral on a pair of components, before passing to orbital quotients. -/
structure Term where
  A : letI := c.affine
      letI := c.finiteType
      letI := d.affine
      letI := d.finiteType
      ArchLevi α β
  compatible :
    letI := c.affine
    letI := c.finiteType
    letI := d.affine
    letI := d.finiteType
    A.Compatible c.D d.D
  raw : c.orbital.tests.Test →L[ℂ] d.orbital.tests.Test
  formula :
    letI := c.affine
    letI := c.finiteType
    letI := d.affine
    letI := d.finiteType
    ∀ f, d.orbital.value (raw f) = A.P.constant c.D.ω (c.orbital.value f)

variable {c d} (T : Term c d)

def Term.common (q : Regular α) (p : Regular β) : Prop :=
    letI := c.affine
    letI := c.finiteType
    letI := d.affine
    letI := d.finiteType
    T.A.Common c.D d.D q p

theorem Term.evaluation (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    {q : Regular α} {p : Regular β} (h : T.common q p) (f : c.orbital.tests.Test) :
    d.orbital.tests.orbital p (T.raw f) = c.orbital.tests.orbital q f := by
  let _ := c.affine
  let _ := c.affineHom
  let _ := c.finiteType
  let _ := c.norm
  let _ := c.normedSpace
  let _ := c.charts
  let _ := d.affine
  let _ := d.affineHom
  let _ := d.finiteType
  let _ := d.norm
  let _ := d.normedSpace
  let _ := d.charts
  exact ArchLevi.Common.evaluation c.M d.M h T.compatible orbit c.h d.h f (T.raw f) (T.formula f)

end Component

variable {K J : MW.KSpace} (C : Data K) (B : Data J)

/-- One ambient component and one test integral for each component of the Levi. -/
structure Terms where
  along : J.family.Index → K.family.Index
  term : ∀ j, Component.Term (C (along j)) (B j)

namespace Terms
variable {C B} (T : Terms C B)

/-- Assemble the continuous component maps on the finite products of tests. -/
def raw : (invariant C).tests.Test →L[ℂ] (invariant B).tests.Test :=
  ContinuousLinearMap.pi fun j => (T.term j).raw.comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun i => (C i).orbital.tests.Test) (T.along j))

/-- A common pair in the prescribed components, with compatible measures and Jacobian. -/
def Pairs (x : Column K) (y : Column J) : Prop :=
  ∃ q, (T.term y.1).common q y.2 ∧ x = ⟨T.along y.1, q⟩

def regular : Set (invariant B).tests.Index := {y | ∃ x, T.Pairs x y}

variable {T} {x : Column K} {y : Column J}

theorem Pairs.evaluation (h : T.Pairs x y) (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    (f : (invariant C).tests.Test) :
    (invariant B).tests.orbital y (T.raw f) = (invariant C).tests.orbital x f := by
  obtain ⟨q, hq, rfl⟩ := h
  exact (T.term y.1).evaluation orbit hq (f (T.along y.1))

/-- Compatibility of a map of invariant quotients with the test integral. -/
def Realizes (T : Terms C B) (L : I C →L[ℂ] I B) : Prop :=
  ∀ f, L ((invariant C).proj f) = (invariant B).proj (T.raw f)

theorem Pairs.eval (h : T.Pairs x y) (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    {L : I C →L[ℂ] I B} (hl : T.Realizes L) (f : I C) :
    (invariant B).tests.eval y (L f) = (invariant C).tests.eval x f := by
  obtain ⟨f, rfl⟩ := (invariant C).proj_surjective f
  rw [hl]
  exact h.evaluation orbit f

universe v w
variable {P : Type v} {Q : Type w} [TopologicalSpace P] [TopologicalSpace Q]
  {p : ArchOrbital.Parameter (invariant C) P} {q : ArchOrbital.Parameter (invariant B) Q}
  [TopologicalSpace (invariant B).tests.Index]

/-- Regular comparison gives a restriction with scalar one on a dense common locus. -/
def restriction (T : Terms C B) (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    (up : Q → P) (hu : Continuous up) (hp : ∀ x y, T.Pairs x y → p.index x = up (q.index y))
    (hd : Dense T.regular) (hi : Continuous q.index)
    (he : ∀ g, Continuous (fun j => (invariant B).tests.orbital j g)) :
    ArchOrbital.RawRestriction p q where
  raw := T.raw
  up := up
  continuous_up := hu
  regular := T.regular
  dense := hd
  continuous_index := hi
  continuous_eval := he
  formula y hy := by
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, hp x y hx, 1, fun f => (hx.evaluation orbit f).trans (one_mul _).symm⟩

theorem realizes_restriction (T : Terms C B) (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    (up : Q → P) (hu : Continuous up) (hp : ∀ x y, T.Pairs x y → p.index x = up (q.index y))
    (hd : Dense T.regular) (hi : Continuous q.index)
    (he : ∀ g, Continuous (fun j => (invariant B).tests.orbital j g)) :
    T.Realizes (T.restriction orbit up hu hp hd hi he).descend := fun _ => rfl

end Terms
end Langlands.Endoscopy.GeometricTransfer.KOrbital

namespace Langlands.Endoscopy.GeometricTransfer.KDiagram.Fibers.Matching
open SimultaneousTransfer Filter Asymptotics
open scoped _root_.Topology RealStable
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  {O : Set K.points} {F : Z.Fibers s O}
  {L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI} {H : F.Matching L}
  {G : Layers Z.diagram} {v : (KOrbital.invariant C).Ray}

/-- The common regular orbital comparison supplies the Levi branch of the sampled
reduction with multiplier one, even if common points occur only along a subsequence. -/
theorem Reduction.ofTerms (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    (p : Z.Proper) (T : KOrbital.Terms C (Z.components p)) (hT : T.Realizes (Z.constant p))
    (q : (KOrbital.invariant (Z.components p)).Ray)
    (R : ∀ e i, (Z.components p i).Rows ((Z.leviDiagram G p).upper e).E)
    (ht : ∀ e, ((Z.leviDiagram G p).rows R e).IsTransfer (Z.leviTransfer G p e))
    (D : (Z.leviDiagram G p).MatrixRay R (F.leviLocus G p) q)
    (align : ∃ᶠ t in 𝓝[>] (0 : ℝ), T.Pairs (v.point t) (q.point t)) : H.Reduction G v := by
  refine .levi p q R ht D (fun _ => 1) ?_ ?_
  · exact isBigO_const_const _ (one_ne_zero (α := ℝ)) _
  · intro x
    refine align.mono fun t ht' => ?_
    rw [one_mul, ht'.eval orbit hT x]

end Langlands.Endoscopy.GeometricTransfer.KDiagram.Fibers.Matching
