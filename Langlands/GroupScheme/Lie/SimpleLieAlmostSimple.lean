import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Reductive.AlmostSimple
import Langlands.GroupScheme.Reductive.Noncommutativity
import Langlands.GroupScheme.Lie.SubgroupLieIdeal
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Rational.ActionLieRigidity
import Langlands.GroupScheme.Rational.SemigroupTriviality

/-! # Semisimple groups with simple Lie algebra are almost simple

A semisimple group over a field whose tangent Lie algebra is simple has no smooth connected
closed normal subgroups other than the identity and the whole group.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- A semisimple group over a field whose tangent Lie algebra over that field is a simple
Lie algebra is almost simple. -/
def SimpleLieAlgebraAlmostSimpleStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsSemisimple G →
    LieAlgebra.IsSimple k (Additive (lieKernel G k)) → IsAlmostSimple G

theorem simpleLieAlgebraAlmostSimple : SimpleLieAlgebraAlmostSimpleStatement.{u} := by
  intro k _ G _ _ hG hs
  let : Smooth G.X.hom := hG.isConnectedReductive.smooth
  let : ConnectedSpace G.X.left := hG.isConnectedReductive.connectedSpace
  refine ⟨hG, hG.noncommutative_of_nontrivial ?_, ?_⟩
  · intro hbot
    apply hs.non_abelian
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range (𝟙 G)) :=
      SubgroupFunctor.mem_range.2 ⟨x.toMul.val, Category.comp_id _⟩
    rw [hbot, RelativeRoot.tangentSubmodule_bot, Submodule.mem_bot] at hx
    rw [hx, zero_lie]
  · intro H i hi hsm hconn hnorm
    have hrep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
    let : IsAffineHom H.X.hom := hi.isAffineHom
    let : LocallyOfFiniteType H.X.hom := hi.locallyOfFiniteType
    let : ConnectedSpace H.X.left := hconn
    let I : LieIdeal k (Additive (lieKernel G k)) :=
      { RelativeRoot.tangentSubmodule (SubgroupFunctor.range i) with
        lie_mem := fun {x _} hy =>
          (SubgroupFunctor.range i).lie_lie_mem_of_isNormal hnorm i hrep x hy }
    rcases hs.eq_bot_or_eq_top I with h | h
    · left
      apply RelativeRoot.eq_bot_of_isRepresentedBy_of_tangentSubmodule_eq_bot i hrep
      have := congrArg (fun J : LieIdeal k (Additive (lieKernel G k)) => J.toSubmodule) h
      exact this
    · right
      apply RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top i hrep hi hsm
      have := congrArg (fun J : LieIdeal k (Additive (lieKernel G k)) => J.toSubmodule) h
      exact this

end Langlands.GroupScheme
