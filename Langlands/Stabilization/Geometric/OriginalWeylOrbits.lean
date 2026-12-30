import Langlands.Stabilization.Geometric.UnipotentOmittedProducts

/-! # The Weyl quotient of the original Levi list -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Geometric.CoefficientCase.StableLevel.LeviLists

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {R : StableLevel A p S} (Y : R.LeviLists)

/-- The original Weyl group acts on the Levi and on the Levi with a datum. -/
structure Original where
  level : A.V ⊆ S
  W : Type
  [grp : Group W]
  [finite : Finite W]
  [levis : MulAction W (WithTop R.L.Index)]
  [data : MulAction W Y.Old]
  projection : ∀ (w : W) (x : Y.Old), (w • x).val.1 = w • x.val.1

attribute [instance] Original.grp Original.finite Original.levis Original.data

namespace Original

variable {Y} (D : Y.Original)

abbrev Classes := Quotient (MulAction.orbitRel D.W Y.Old)

def classify (x : Y.Old) : D.Classes := Quotient.mk _ x

theorem classify_out (b : D.Classes) : D.classify b.out = b := Quotient.out_eq b

theorem classify_move (b : D.Classes) (w : D.W) : D.classify (w • b.out) = b := by
  refine Eq.trans ?_ (D.classify_out b)
  exact Quotient.sound (show w • b.out ∈ MulAction.orbit D.W b.out from ⟨w,rfl⟩)

theorem classes_finite : Finite D.Classes := by
  have := R.L.finite
  have : ∀ i, Finite (R.X.atLevi i).C.proper.reps.Index := fun i => (R.X.atLevi i).C.proper.reps.finite
  have : Finite R.Position := by unfold Position; infer_instance
  have : Finite Y.Old := Finite.of_injective (Y.old D.level) (Y.old D.level).injective
  exact Finite.of_surjective D.classify fun b => ⟨b.out,D.classify_out b⟩

/-- Permutations on the enlarged list, fixing the complement of the old list. -/
def move : D.W →* Equiv.Perm R.Position :=
  (Equiv.Perm.extendDomainHom (Equiv.ofInjective (Y.old D.level) (Y.old D.level).injective)).comp
    (MulAction.toPermHom D.W Y.Old)

theorem move_old (w : D.W) (x : Y.Old) : D.move w (Y.old D.level x) = Y.old D.level (w • x) :=
  Equiv.Perm.extendDomain_apply_image (MulAction.toPermHom D.W Y.Old w)
    (Equiv.ofInjective (Y.old D.level) (Y.old D.level).injective) x

theorem separate (b c : D.Classes) (w u : D.W)
    (he : D.move w (Y.old D.level b.out) = D.move u (Y.old D.level c.out)) : b = c := by
  rw [D.move_old,D.move_old] at he
  exact (D.classify_move b w).symm.trans ((congrArg D.classify ((Y.old D.level).injective he)).trans
    (D.classify_move c u))

def marked (b : D.Classes) : MarkedAction where
  group := D.W
  space := WithTop R.L.Index
  point := b.out.val.1

/-- The relative quotient of the Levi stabilizer, identified with the
relative group in the quasi-split form. -/
structure Relative (b : D.Classes) where
  ambient : LeviWeylAction.{0}
  project : (D.marked b).stab →* ambient.relative.group
  onto : Function.Surjective project
  stabilizer : ∀ w : (D.marked b).stab, (show D.W from w.val) • b.out = b.out ↔
    project w • ambient.relative.point = ambient.relative.point

namespace Relative

variable {D} {b : D.Classes} (P : D.Relative b)

def inner : LeviWeylAction where
  levis := D.marked b
  relative := P.ambient.relative
  project := P.project
  onto := P.onto

def transport : P.inner.Transport P.ambient.relative (MulEquiv.refl _) R.Position where
  move := D.move
  point := Y.old D.level b.out
  forget := Sigma.fst
  projection w := by
    change (D.move _ (Y.old D.level b.out)).1 = _
    rw [D.move_old]
    exact D.projection w b.out
  datum w := by
    change D.move _ (Y.old D.level b.out) = _ ↔ _
    rw [D.move_old,(Y.old D.level).injective.eq_iff]
    exact P.stabilizer w

theorem translated (z : P.inner.levis.Orbit × P.ambient.relative.Orbit) :
    P.transport.fibre.index z = Y.old D.level ((show D.W from P.transport.fibre.translate z) • b.out) :=
  D.move_old _ _

theorem levi (z : P.inner.levis.Orbit × P.ambient.relative.Orbit) :
    (P.transport.fibre.index z).1 = (show WithTop R.L.Index from z.1.val) :=
  (P.transport.projection (P.transport.fibre.translate z)).trans (P.transport.fibre.base z)

def base : R.Position := P.transport.fibre.index (P.inner.levis.base,P.ambient.relative.base)

theorem base_levi : P.base.1 = b.out.val.1 := P.levi _

end Relative

variable (P : ∀ b, D.Relative b)

def positions : PositionOrbit.Family (fun b => (P b).inner.levis)
    (fun b => (P b).ambient.relative) R.Position where
  orbit b := (P b).transport.orbit
  fibre b := (P b).transport.fibre
  disjoint b c w u := D.separate b c w u

theorem range_positions : Set.range (D.positions P).index = Set.range (Y.old D.level) := by
  rw [(D.positions P).range_index]
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨b,w,rfl⟩
    exact ⟨(show D.W from w) • b.out,(D.move_old w b.out).symm⟩
  · rintro ⟨x,rfl⟩
    let b := D.classify x
    have he : x ∈ MulAction.orbit D.W b.out := Quotient.exact (D.classify_out b).symm
    obtain ⟨w,hw⟩ := he
    exact ⟨b,w,(D.move_old w b.out).trans (congrArg (Y.old D.level) hw)⟩

def coordinates : (Σ b, (P b).inner.levis.Orbit × (P b).ambient.relative.Orbit) ≃ Y.Old :=
  Equiv.ofBijective
    (fun z => (show D.W from (P z.1).transport.fibre.translate z.2) • z.1.out) (by
      constructor
      · intro i j he
        exact (D.positions P).index.injective (((P i.1).translated i.2).trans
          ((congrArg (Y.old D.level) he).trans ((P j.1).translated j.2).symm))
      · intro x
        have hx : Y.old D.level x ∈ Set.range (D.positions P).index := by
          rw [D.range_positions]
          exact ⟨x,rfl⟩
        obtain ⟨z,hz⟩ := hx
        exact ⟨z,(Y.old D.level).injective (((P z.1).translated z.2).symm.trans hz)⟩)

theorem coordinates_class (z) : D.classify (D.coordinates P z) = z.1 := D.classify_move z.1 _

end Original
end Langlands.Stabilization.Geometric.CoefficientCase.StableLevel.LeviLists
