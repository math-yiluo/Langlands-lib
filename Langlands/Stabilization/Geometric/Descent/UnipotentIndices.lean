import Langlands.Stabilization.Geometric.Descent.PureUnipotent
import Langlands.Stabilization.Geometric.Descent.InvariantOrbit
import Langlands.Stabilization.Geometric.UnipotentRationalLabels

/-! # Rational unipotent indices on one component of the descendant -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {H : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)} {l : H.Index}

/-- Classes under full conjugacy at `S` with a rational unipotent representative
in the specified component. -/
def UnipotentIndices (H : GlobalKGroup F) (S : Finset (Place F)) (l : H.Index) :
    Set (ConjClasses (H.ComponentPoints S (H.indices S l))) :=
  {c | ∃ x : (H.component l).points, (H.component l).Unipotent x ∧
    ConjClasses.mk (H.rationalAt S l x) = c}

namespace UnipotentIndices

theorem mem_iff (c : ConjClasses (H.ComponentPoints S (H.indices S l))) :
    c ∈ UnipotentIndices H S l ↔ (⟨l, c⟩ : Σ i, ConjClasses (H.ComponentPoints S (H.indices S i))) ∈
      H.rationalUnipotentLabels S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨l, x, hx, rfl⟩
  · rintro ⟨i, x, hx, h⟩
    obtain rfl : l = i := congrArg Sigma.fst h
    exact ⟨x, hx, (eq_of_heq (Sigma.mk.inj h).2).symm⟩

theorem finite (U : H.UnipotentRepresentatives S) (l : H.Index) :
    (UnipotentIndices H S l).Finite := by
  let I := ∀ v : S, ↥(U.reps v (H.indices S l v))
  let f : I → ConjClasses (H.ComponentPoints S (H.indices S l)) :=
    fun y => ConjClasses.mk (fun v => (y v).val)
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  choose y hy hxy using fun v : S => U.covers v (H.indices S l v) _
    (hx.localize ((H.localization v.val).component l))
  choose g hg using fun v => isConj_iff.mp (hxy v)
  refine ⟨fun v => ⟨y v, hy v⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
  exact isConj_iff.mpr ⟨g, funext hg⟩

variable (c : ↥(UnipotentIndices H S l))

def rep : (H.component l).points := c.property.choose

theorem unipotent : (H.component l).Unipotent (rep c) := c.property.choose_spec.1

theorem mk_rep : ConjClasses.mk (H.rationalAt S l (rep c)) = c.val := c.property.choose_spec.2

theorem eq_iff (d : ↥(UnipotentIndices H S l)) : c = d ↔
    IsConj (H.rationalAt S l (rep c)) (H.rationalAt S l (rep d)) := by
  rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_rep, mk_rep, Subtype.val_inj]

theorem covers {x : (H.component l).points} (hx : (H.component l).Unipotent x) :
    ∃ b : ↥(UnipotentIndices H S l), IsConj (H.rationalAt S l x) (H.rationalAt S l (rep b)) := by
  refine ⟨⟨_, x, hx, rfl⟩, ?_⟩
  rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_rep]

variable (hb : UnipotentBoundedStatement.{u}) (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)

/-- The pure rational representative of the index, equipped with its orbital class. -/
def orbit (ζ : Z.Character) (hb : UnipotentBoundedStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) : RationalOrbit ζ S :=
  RationalOrbit.pure ζ hb hS (unipotent c)

theorem orbital_mem {T : GeometricTests ζ S} (D : DistributionBasis ζ S T) :
    D.orbital (orbit c ζ hb hS).orbitalClass ∈ D.ΓunipAt (H.indices S l) := by
  change (D.semisimple _).val = Z.orbit (Z.domain S) _ 1
  rw [RationalOrbit.semisimple_orbital]
  change Z.orbit (Z.domain S) _ (H.rationalAt S l 1) = _
  rw [map_one]

end UnipotentIndices

end Langlands.Stabilization.Geometric.Descent
