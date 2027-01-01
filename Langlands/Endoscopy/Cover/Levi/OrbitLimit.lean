import Langlands.Endoscopy.Cover.Levi.OrbitTransition
import Mathlib.FieldTheory.IsSepClosed

/-! # The canonical Weyl orbit datum as a limit over maximal tori -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

section
variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {M G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom G.X.hom]
  (i : M ⟶ G)

/-- Compatible families of Weyl orbits over the maximal tori of `M`. -/
def LeviOrbitLimit :=
  {x : ∀ a : LeviMaximalTorus M, a.orbits K i //
    ∀ (a b : LeviMaximalTorus M) (f : b.orbits K i ≃ a.orbits K i),
      LeviMaximalTorus.IsTransition K a b i f → f (x b) = x a}

variable {K} {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The actions and labels on compatible families are the ones seen by
evaluation at every maximal torus. -/
def IsLeviLimitDatum (q : M ⟶ A.toGrp) [Finite (LeviOrbitLimit K i)]
    (D : CoverDatum F K A (LeviOrbitLimit K i)) : Prop :=
  ∀ a : LeviMaximalTorus M,
    (∃ E : CoverDatum F K A (a.orbits K i), a.IsOrbitModel i q E) ∧
    ∃ e : LeviOrbitLimit K i ≃ a.orbits K i, (∀ x, e x = x.val a) ∧
      ∀ E : CoverDatum F K A (a.orbits K i), a.IsOrbitModel i q E → D.IsLabelEquiv E e

end

/-- Definition 6.1.2 over the separable closure, with coherent transitions,
finiteness and the canonical identifications as labelled signed sets. -/
def LeviOrbitLimitStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G) (hi : IsTwistedLevi i),
    letI := hi.levi.isAffineHom
    letI := hi.ambient.isAffineHom
    Nonempty (LeviMaximalTorus M) ∧
    (∀ a : LeviMaximalTorus M, LeviMaximalTorus.IsTransition K a a i (Equiv.refl _)) ∧
    (∀ (a b c : LeviMaximalTorus M) (f : b.orbits K i ≃ a.orbits K i)
      (g : c.orbits K i ≃ b.orbits K i), LeviMaximalTorus.IsTransition K a b i f →
      LeviMaximalTorus.IsTransition K b c i g → LeviMaximalTorus.IsTransition K a c i (g.trans f)) ∧
    ∃ _ : Finite (LeviOrbitLimit K i),
      ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (q : M ⟶ A.toGrp),
        IsLeviAbelianization q →
        ∃! D : CoverDatum F K A (LeviOrbitLimit K i), IsLeviLimitDatum i q D

end Langlands.Endoscopy.Cover
