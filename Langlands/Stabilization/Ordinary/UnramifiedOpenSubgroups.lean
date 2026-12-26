import Langlands.Endoscopy.Global.EllipticData

/-! # Finiteness of open subgroups of bounded index containing inertia outside a finite set -/

open Langlands.Global
open Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary

/-- Hermite–Minkowski in Galois form (Neukirch, *Algebraic Number Theory*, III (2.13)): for a
number field `F`, restriction maps `b v` from the absolute Galois groups of the completions at
the finite places, a finite set of places `V` and a bound `N`, only finitely many open normal
subgroups of `Gal(F̄/F)` of index at most `N` contain the image of the inertia subgroup at every
finite place outside `V`. -/
def UnramifiedOpenSubgroupsFiniteStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (b : ∀ v : FinitePlace F, ClosureMap F (AtPlace F (.inr v)))
    (V : Finset (Place F)) (N : ℕ),
    {U : Subgroup (Field.absoluteGaloisGroup F) |
      IsOpen (U : Set (Field.absoluteGaloisGroup F)) ∧ U.Normal ∧ U.index ≤ N ∧
        ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
          (inertia v).map (b v).res.toMonoidHom ≤ U}.Finite

end Langlands.Stabilization.Ordinary
