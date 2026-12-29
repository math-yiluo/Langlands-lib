import Langlands.Stabilization.Geometric.Descent.EllipticTorusImage
import Langlands.Stabilization.Geometric.Descent.ProperClass
import Langlands.Stabilization.Geometric.Descent.SingleRational
import Langlands.Stabilization.Geometric.Descent.StableSupplement
import Langlands.Stabilization.Geometric.Descent.FibreSlice

/-! # Global elliptic images of the semisimple part in the descent sums -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}

/-- The elliptic bounded global image sought after (6.2). The quasi-split
component may be present already or supplied by a quasi-split inner twist.
The matching tuple belongs to a semisimple orbit in the given part. -/
def HasEllipticImage (G : GlobalKGroup F) (S : Finset (Place F))
    (p : (globalCharacter G).Part S) : Prop :=
  (∃ i : G.Index, IsQuasiSplit (G.component i).G ∧
    ∃ (s : (G.component i).points) (u : G.ComponentPoints S (G.indices S i)),
      IsElliptic (G.component i).reductive s ∧ BoundedOutside S s ∧ StableLiftAt G S i u s ∧
      ∃ c ∈ p.val, (⟨G.indices S i, u⟩ : G.Points S) ∈ c.val) ∨
  ∃ (t : GlobalQuasiSplitTwist G) (s : t.star.points), t.star.Semisimple s ∧
    IsElliptic t.star.reductive s ∧ BoundedOutside S s ∧
    ∃ c ∈ p.val, ∃ u ∈ c.val, t.MatchesPoint s S u

/-- Matching through embeddings of one global elliptic maximal torus.
The matching condition uses the chosen localizations of the enlarged family. -/
def TorusMatch (G : GlobalKGroup F) (S : Finset (Place F)) (u : G.Points S)
    (C : Component F) (x : C.points) : Prop :=
  ∃ (t : GlobalQuasiSplitTwist G) (E : EllipticTorusImage C t.star x), t.MatchesPoint E.image S u

variable {p : (globalCharacter G).Part S}

theorem TorusMatch.global {C : Component F} {x : C.points} {u : G.Points S}
    (h : TorusMatch G S u C x) (hb : BoundedOutside S x)
    {c : (globalCharacter G).SS S} (hc : c ∈ p.val) (hu : u ∈ c.val) : HasEllipticImage G S p := by
  obtain ⟨t, E, hm⟩ := h
  exact Or.inr ⟨t, E.image, E.semisimple, E.elliptic_image, E.bounded_iff.mpr hb, c, hc, u, hu, hm⟩

/-- Global torus comparison on the inner form, independent of the test
functions and of all coefficient systems. -/
def InnerTori (G : GlobalKGroup F) (S : Finset (Place F)) : Prop :=
  ∀ (i : G.Index) (x : (G.component i).points), (G.component i).Semisimple x →
    IsElliptic (G.component i).reductive x → BoundedOutside S x →
    TorusMatch G S ⟨G.indices S i, G.rationalAt S i x⟩ (G.component i) x

variable {T : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S T}
    {N : CoefficientFamilies.{0,0,0,0} D} {a : D.Γ}

theorem image_of_weight (Y : MeasuredSystem (q := globalExtension G) W N a
    rationalComponentRatio unipotentBounded) (ht : InnerTori G S)
    (d : RationalFibre (globalExtension G) (D.semisimple a)) (hd : Y.sum.weight d ≠ 0) :
    HasEllipticImage G S a.1 := by
  let R := Y.rep d hd
  apply (ht R.i R.s R.semisimple R.elliptic R.bounded).global R.bounded (D.liesOver a)
  rw [R.orbit_eq Y.hS]
  exact (globalTorus G).mem_orbit _ _ _

/-- The torus embedding and local matching needed from each contributing
auxiliary section. No assumption about its unipotent coefficient is made. -/
def ProperTori {A : CoefficientCase.{0,0,0,0} F} {ha : A ∈ W.cases} {b : A.D.Γ}
    (G : GlobalKGroup F) (S : Finset (Place F)) (c : (globalCharacter G).SS S)
    (X : ∀ x : ↥(properRows A b), ProperRow.Model ha x) : Prop :=
  ∀ (x : ↥(properRows A b)) (d : (X x).Lifts), ∃ u ∈ c.val, TorusMatch G S u
    ((ProperRow.aux x).base.component ((ProperRow.aux x).extension.index (X x).B.i))
    ((X x).Y.rep d.val).image

theorem image_of_proper {A : CoefficientCase.{0,0,0,0} F} {ha : A ∈ W.cases} {b : A.D.Γ}
    (hS : A.V = S) {c : (globalCharacter G).SS S} (hc : c ∈ p.val)
    {X : ∀ x : ↥(properRows A b), ProperRow.Model ha x} (ht : ProperTori G S c X)
    (x : ↥(properRows A b)) (d : (X x).Lifts) : HasEllipticImage G S p := by
  obtain ⟨u, hu, hm⟩ := ht x d
  apply hm.global _ hc hu
  rw [← hS]
  exact ((X x).globalClass_spec d).2.1

namespace PlainStableRows

variable (P : PlainStableRows W N)

private theorem in_part {e : D.ΔE} (B : StableBase (q := globalExtension G) D e) :
    ∃ c ∈ e.1.val, (⟨G.indices S B.i, B.x⟩ : G.Points S) ∈ c.val := by
  obtain ⟨c, hc, he⟩ := B.block
  refine ⟨c, hc, ?_⟩
  have hx : (globalExtension G).pointsAt S (G.indices S B.i) B.y.val = B.x :=
    eq_of_heq (Sigma.mk.inj B.projects).2
  have hy : B.y.val = B.x := by
    rw [← hx]
    funext v
    change B.y.val v = rationalPoints.map (CategoryTheory.CategoryStruct.id _) (B.y.val v)
    simp [rationalPoints.map_apply]
  rw [← hy, he]
  exact (globalTorus G).mem_orbit _ _ _

theorem image_of_lift {j : D.delta p} (L : P.LiftedIndex j) : HasEllipticImage G S p :=
  Or.inl ⟨(P.base L.a).i, (P.base L.a).ambient, _, (P.base L.a).x,
    P.elliptic_lift L.a L.lift, P.bounded L.a L.lift,
    ((P.data L.a).rep L.lift.val).matchesAt, in_part (P.base L.a)⟩

theorem no_image (h : ¬ HasEllipticImage G S p) :
    (Function.support fun j : D.delta p => P.prediction ⟨p, j⟩).Finite ∧
    ∀ i : D.gamma p, P.supplement ⟨p, i⟩ = 0 :=
  P.no_lift fun _ => ⟨fun L => h (P.image_of_lift L)⟩

end PlainStableRows
end Langlands.Stabilization.Geometric.Descent.TrivialQuotient
