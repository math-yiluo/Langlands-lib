import Langlands.Stabilization.Local.Archimedean.DifferentialSystem
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators

/-! # The stable differential operator and the proper endoscopic corrections -/

noncomputable section
namespace Langlands.Stabilization.Local.Archimedean

universe u v w x y i

/-- One level of IX.2.1 (1). `T` indexes the nonidentity elliptic parameters.
The operators are transported to the common torus. Only the restrictions of
these linear maps to the respective centres enter the equations. -/
structure StableRadial (S : DifferentialSystem.{u,v,w,x,y}) [Algebra ℂ S.Op] where
  T : S.Levi → S.Levi → Type i
  [finite : ∀ M G, Fintype (T M G)]
  weight : ∀ M G, T M G → ℂ
  ordinary : S.Levi → S.Levi → S.Sym →ₗ[ℂ] S.Op
  lower : ∀ M G, T M G → S.Sym →ₗ[ℂ] S.Op

attribute [instance] StableRadial.finite

namespace StableRadial
variable {S : DifferentialSystem.{u,v,w,x,y}} [Algebra ℂ S.Op]
  (A : StableRadial.{u,v,w,x,y,i} S)

def term (M G : S.Levi) (s : A.T M G) : S.Sym →ₗ[ℂ] S.Op :=
  A.weight M G s • A.lower M G s

def stable (M G : S.Levi) : S.Sym →ₗ[ℂ] S.Op :=
  A.ordinary M G - ∑ s, A.term M G s

/-- The finite sums after transporting the auxiliary operators, grouping by
Levi, and splitting the endoscopic index as on pp. 1003–1004. `B` includes the
outer weight. `X` and `Y` are contributions in the trivial and nontrivial
fibres respectively, with the inner weights included and zero off the fibre. -/
structure Descent where
  Λ : S.Levi → (G : S.Levi) → S.Test G → S.Fun
  B : ∀ M G, A.T M G → S.Test G → S.Fun
  X : ∀ (M : S.Levi) (_L G : S.Levi), A.T M G → S.Test G → S.Fun
  Y : ∀ M L G, A.T M L → A.T M G → S.Test G → S.Fun
  recursion : ∀ M G, M ≤ G → ∀ f,
    S.integral M G f = Λ M G f - ∑ t, B M G t f
  ordinaryEq : ∀ M G, M ≤ G → ∀ (z : S.centre G) (f : S.Test G),
    Λ M G (z • f) = ∑ L ∈ S.between M G, A.ordinary M L z • Λ L G f
  lowerEq : ∀ M G, M ≤ G → ∀ (t : A.T M G) (z : S.centre G) (f : S.Test G),
    B M G t (z • f) = ∑ L ∈ S.between M G,
      (A.stable M L z • X M L G t f + ∑ s, A.term M L s z • Y M L G s t f)
  empty : ∀ M G, M ≤ G → ∀ t f, X M G G t f = 0
  principal : ∀ M L G, M ≤ L → L ≤ G → ∀ f,
    ∑ t, X M L G t f = Λ L G f - S.integral L G f
  proper : ∀ M L G, M ≤ L → L ≤ G → ∀ s f,
    ∑ t, Y M L G s t f = Λ L G f

end StableRadial

/-- The stable operator recursion gives the unique solution of the stable
weighted orbital differential equations under the descent identities. -/
def StableRadialStatement : Prop :=
  ∀ (S : DifferentialSystem.{u,v,w,x,y}) [Algebra ℂ S.Op]
    (A : StableRadial.{u,v,w,x,y,i} S) (_ : A.Descent),
    S.SolvesEquations (fun M G => A.stable M G) ∧
      ∀ D, S.SolvesEquations D → ∀ M G, M ≤ G → ∀ z ∈ S.centre G, D M G z = A.stable M G z

end Langlands.Stabilization.Local.Archimedean
