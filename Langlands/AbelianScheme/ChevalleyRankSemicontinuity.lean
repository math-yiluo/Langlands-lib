import Langlands.AbelianScheme.CommutativeChevalleyStatement
import Langlands.GroupScheme.RelativeIdentityComponent
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Semicontinuity of the abelian and affine ranks

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 5.6.3, printed p. 100.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The commutative group scheme `G` over an algebraically closed field `Ω` has abelian rank `a`
and affine rank `t`: its identity component `J` (an open subgroup representing the relative
identity component) maps onto an abelian variety of dimension `a` by a homomorphism whose kernel
is smooth of dimension `t`, affine and connected. -/
def HasChevalleyRanks {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (G : CommGroupScheme (Spec (CommRingCat.of Ω))) (a t : ℕ) : Prop :=
  ∃ (J : CommGroupScheme (Spec (CommRingCat.of Ω))) (i : J ⟶ G),
    GroupScheme.IsRelativeIdentityComponent G.toGrp (CommGroupScheme.groupHom i) ∧
    ∃ (B : AbelianScheme (Spec (CommRingCat.of Ω))) (q : J ⟶ B.toCommGroupScheme),
      B.HasRelativeDimension a ∧ Surjective (CommGroupScheme.hom q) ∧
      SmoothOfRelativeDimension t (CommGroupScheme.kernel q).X.hom ∧
      IsAffineHom (CommGroupScheme.kernel q).X.hom ∧
      ConnectedSpace (CommGroupScheme.kernel q).X.left

/-- The set of points `x` of `S` over which some geometric fibre of `P` has ranks `(a, t)`
satisfying `p a t`. -/
def chevalleyRankLocus {S : Scheme.{u}} (P : CommGroupScheme S) (p : ℕ → ℕ → Prop) : Set S :=
  {x | ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (s : Spec (CommRingCat.of Ω) ⟶ S)
    (a t : ℕ), x ∈ Set.range s ∧ HasChevalleyRanks ((CommGroupScheme.baseChange s).obj P) a t ∧
      p a t}

/-- Ngô 5.6.3. Let `P` be a smooth commutative group scheme over a scheme `S`. Every geometric
fibre of `P` has an abelian rank `a` and an affine rank `t`, which depend only on the image point
in `S`. The abelian rank is lower semicontinuous and the affine rank upper semicontinuous: for
every `n`, the points where `a ≥ n` and the points where `t ≤ n` form open subsets of `S`. -/
def ChevalleyRankSemicontinuityStatement : Prop :=
  ∀ (S : Scheme.{u}) (P : CommGroupScheme S), Smooth P.X.hom →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S),
      ∃ a t : ℕ, HasChevalleyRanks ((CommGroupScheme.baseChange s).obj P) a t) ∧
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
      (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω'] (s' : Spec (CommRingCat.of Ω') ⟶ S)
      (a t a' t' : ℕ), Set.range s = Set.range s' →
      HasChevalleyRanks ((CommGroupScheme.baseChange s).obj P) a t →
      HasChevalleyRanks ((CommGroupScheme.baseChange s').obj P) a' t' → a = a' ∧ t = t') ∧
    (∀ n : ℕ, IsOpen (chevalleyRankLocus P fun a _ => n ≤ a)) ∧
    (∀ n : ℕ, IsOpen (chevalleyRankLocus P fun _ t => t ≤ n))

end Langlands.AbelianScheme
