import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Derived.Basic
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Mathlib.Algebra.Lie.AdjointAction.Basic

/-! # Pinned root sum, principal height spaces and triple equations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The sum of the simple-root vectors specified by the pinning. -/
def principalPlus : Additive (lieKernel G k) :=
  ∑ a : p.base.support, p.pinning.rootVector a

/-- The height grading uses the full torus at zero, including central directions. -/
def principalGrade (n : ℤ) : Submodule k (Additive (lieKernel G k)) :=
  if n = 0 then (SubgroupFunctor.range p.inclusion).lie k
  else ⨆ (i : p.rootIndex) (_ : p.base.height i = n),
    weightSpace p.inclusion (p.rootDatum.root i)

/-- The Lie centralizer of the pinned sum. -/
def principalCentralizer : Submodule k (Additive (lieKernel G k)) :=
  LinearMap.ker (LieAlgebra.ad k _ (principalPlus p))

/-- Ngô §1.2, with the zero triple as convention in the absence of roots.
The last clause fixes the lowering vector even for tori in characteristic two. -/
def IsPrincipalTriple (h f : Additive (lieKernel G k)) : Prop :=
  h ∈ (SubgroupFunctor.range p.inclusion).lie k ∧
  h ∈ (derivedSubgroup G).lie k ∧
  ⁅h, principalPlus p⁆ = (2 : k) • principalPlus p ∧
  ⁅h, f⁆ = (-2 : k) • f ∧
  ⁅principalPlus p, f⁆ = h ∧
  (IsEmpty p.rootIndex → f = 0)

/-- The root height decomposition and its compatibility with the Lie bracket.
These properties do not require a bound on the characteristic. -/
def PrincipalHeightStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    iSup (principalGrade p) = ⊤ ∧
    iSupIndep (principalGrade p) ∧
    (∀ (i j : ℤ) (x y : Additive (lieKernel G k)),
      x ∈ principalGrade p i → y ∈ principalGrade p j → ⁅x, y⁆ ∈ principalGrade p (i + j)) ∧
    principalPlus p ∈ principalGrade p 1 ∧
    (∀ n : ℤ, n ≠ 0 → Module.finrank k (principalGrade p n) =
      Nat.card {i : p.rootIndex // p.base.height i = n}) ∧
    Module.finrank k (principalGrade p 0) = Module.finrank ℤ (characterLattice p.torus)

end Langlands.Ngo
