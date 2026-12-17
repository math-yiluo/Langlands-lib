import Langlands.Ngo.Counting.SchemeAverage
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Equivariant induction on schemes with geometric Frobenius twists -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- Geometric solutions of `p • σ^n x = x` for the indicated action. -/
abbrev DegreeFixedTwist (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) (p : geometricPoints k G) (n : ℕ) :=
  letI := geometricAction k G a
  let τ : Equiv.Perm _ := pointFrobenius k X
  FixedTwist p (τ ^ n)

/-- Induction from separated schemes by equivariant localization, with the
disjoint decomposition of all geometric twist fibres in the induction step. -/
def EquivariantInductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [Smooth G.X.hom] (P : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
      [QuasiCompact X.hom], SchemeAction G.toGrp X → Prop),
    (∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [IsSeparated X.hom] (a : SchemeAction G.toGrp X), P X a) →
    (∀ (X U Z : Over (Spec (.of k)))
      [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
      [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsReduced Z.left]
      (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j.left] [IsClosedImmersion i.left]
      (a : SchemeAction G.toGrp X) (b : SchemeAction G.toGrp U) (c : SchemeAction G.toGrp Z),
      Set.range i.left = (Set.range j.left)ᶜ →
      (∀ (T : Over (Spec (.of k))) (g : T ⟶ G.X) (x : T ⟶ U),
        b.act g x ≫ j = a.act g (x ≫ j)) →
      (∀ (T : Over (Spec (.of k))) (g : T ⟶ G.X) (z : T ⟶ Z),
        c.act g z ≫ i = a.act g (z ≫ i)) →
      (∀ (p : geometricPoints k G) (n : ℕ),
        ∃ e : DegreeFixedTwist k G b p n ⊕ DegreeFixedTwist k G c p n ≃
            DegreeFixedTwist k G a p n,
          (∀ x, (e (.inl x)).val = x.val ≫ j) ∧
          (∀ z, (e (.inr z)).val = z.val ≫ i)) →
      P U b → P Z c → P X a) →
    ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      (a : SchemeAction G.toGrp X), P X a

end Langlands.Ngo.Counting
