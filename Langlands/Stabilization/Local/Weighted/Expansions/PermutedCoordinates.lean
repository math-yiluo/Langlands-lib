import Langlands.Stabilization.Local.Weighted.Expansions.InducedCoordinates
import Langlands.Stabilization.Local.Weighted.Expansions.NormalizedEvaluation

/-! # From permuted inducing summands to the fixed twisted blocks -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

namespace EllipticRestriction

/-- Function coordinates for (6) and (7). `F` and `T` evaluate the ambient
models, restricted to the subgroup in (7). The permutation law is imposed
on the inducing spaces, before changing the argument and intertwining. -/
structure PermutedCharts {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) where
  I : Type u
  [finite : Fintype I]
  X : I → Type v
  [addX : ∀ j, AddCommGroup (X j)]
  [modX : ∀ j, Module ℂ (X j)]
  rep : ∀ j, Representation ℂ G (X j)
  adm : ∀ j, IsAdmissible (rep j)
  E : V ≃ₗ[ℂ] (∀ j, X j)
  equivariant : ∀ g v j, E (π g v) j = rep j g (E v j)
  W : Type v
  [addW : AddCommGroup W]
  [modW : Module ℂ W]
  Y : I → Type v
  [addY : ∀ j, AddCommGroup (Y j)]
  [modY : ∀ j, Module ℂ (Y j)]
  c : V →ₗ[ℂ] W
  a : W →ₗ[ℂ] V
  p : ∀ j, W →ₗ[ℂ] Y j
  b : ∀ j, Y j →ₗ[ℂ] X j
  factors : ∀ j, RankOne.NormalizedPath (p j) ((LinearMap.proj j).comp E.toLinearMap) a (b j)
  Z : Type v
  [addZ : AddCommGroup Z]
  [modZ : Module ℂ Z]
  D : I → Type v
  [addD : ∀ j, AddCommGroup (D j)]
  [modD : ∀ j, Module ℂ (D j)]
  ε : ∀ j, Z →ₗ[ℂ] D j
  F : V → G → Z
  T : W → G → Z
  f : ∀ j, X j →ₗ[ℂ] (G → D j)
  t : ∀ j, Y j →ₗ[ℂ] (G → D j)
  detect : ∀ j, Function.Injective (t j)
  source : ∀ j v g, f j (E v j) g = ε j (F v g)
  target : ∀ j w g, t j (p j w) g = ε j (T w g)
  B : Z →ₗ[ℂ] Z
  perm : Equiv.Perm I
  A : ∀ j k, perm j = k → D j →ₗ[ℂ] D k
  inducing : ∀ j k h z, ε k (B z) = A j k h (ε j z)
  scale : ℂ
  arg : G → G
  change : ∀ v g, T (c v) g = scale • B (F v (arg g))

attribute [instance] PermutedCharts.finite PermutedCharts.addX PermutedCharts.modX
  PermutedCharts.addW PermutedCharts.modW PermutedCharts.addY PermutedCharts.modY
  PermutedCharts.addZ PermutedCharts.modZ PermutedCharts.addD PermutedCharts.modD

/-- The action on a fixed inducing summand followed by its own
normalized intertwiner describes the specified model. -/
def PermutedCharts.FixedAction {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    (L : PermutedCharts π) (j : L.I) (h : L.perm j = j)
    {θ : G ≃* G} (M : Model.{u,v} G θ) : Prop :=
  ∃ (e : (L.rep j).Equiv M.J.representation) (d : L.X j →ₗ[ℂ] L.Y j),
    (∀ x g, L.t j (d x) g = L.scale • L.A j j h (L.f j x (L.arg g))) ∧
    ∀ x, e (L.b j (d x)) = M.op (e x)

end EllipticRestriction

open EllipticRestriction

/-- Identification of the contributing blocks of (6) and (7). -/
def PermutedCoordinatesStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (U : V ≃ₗ[ℂ] V) (L : PermutedCharts π), (∀ v, U v = L.a (L.c v)) →
    ∃ B : TwistBlocks.{u,v,v,u} π U, ∃ e : B.I ≃ L.I,
      (∀ j, j ∈ B.fixed ↔ L.perm (e j) = e j) ∧
      ∀ j (h : L.perm (e j) = e j) {θ : G ≃* G} (M : Model.{u,v} G θ),
        L.FixedAction (e j) h M → Identifies B j M

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.PermutedCoordinatesStatement
