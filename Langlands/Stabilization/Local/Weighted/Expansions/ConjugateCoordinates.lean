import Langlands.Stabilization.Local.Weighted.Expansions.InducedCoordinates
import Langlands.Stabilization.Local.Weighted.Expansions.NormalizedEvaluation

/-! # Change of parabolic in the coordinates of III.2.4 (4) -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

namespace EllipticRestriction

/-- Models at the parabolics of a Levi, with normalized transitions
`R P Q` from `Q` to `P`. `C` includes the action on the inducing space,
the change of argument and the modulus factor, before intertwining. -/
structure ParabolicModels (G : Type u) [Group G] where
  Par : Type u
  V : Par → Type v
  [add : ∀ P, AddCommGroup (V P)]
  [mod : ∀ P, Module ℂ (V P)]
  rep : ∀ P, Representation ℂ G (V P)
  R : ∀ P Q, V Q ≃ₗ[ℂ] V P
  equivariant : ∀ P Q g x, R P Q (rep Q g x) = rep P g (R P Q x)
  cocycle : ∀ P Q S x, R P Q (R Q S x) = R P S x
  γ : Equiv.Perm Par
  C : ∀ P, V P →ₗ[ℂ] V (γ P)
  covariance : ∀ P Q x, C P (R P Q x) = R (γ P) (γ Q) (C Q x)

attribute [instance] ParabolicModels.add ParabolicModels.mod

/-- Data before applying the last normalized operator in (4).
`E` includes the identification of the inducing spaces by the powers
of the inverse of the inducing automorphism. -/
structure ConjugateCharts {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    {θ : G ≃* G} (A : TwistExtension θ H D)
    (Y : Model.{u,v} H (.refl H)) (X : Model.{u,v} G θ) where
  M : ParabolicModels.{u,v} G
  base : M.Par
  e : M.V base ≃ₗ[ℂ] X.J
  action : ∀ g x, e (M.rep base g x) = X.J.representation g (e x)
  twisted : ∀ x, e (M.R base (M.γ base) (M.C base x)) = X.op (e x)
  I : Type u
  [finite : Fintype I]
  P : I → M.Par
  E : Y.J ≃ₗ[ℂ] (∀ j, M.V (P j))
  equivariant : ∀ g v j, E (Y.J.representation (A.i g) v) j = M.rep (P j) g (E v j)
  W : Type v
  [add : AddCommGroup W]
  [mod : Module ℂ W]
  c : Y.J →ₗ[ℂ] W
  a : W →ₗ[ℂ] Y.J
  ambient : ∀ v, Y.J.representation A.t (Y.op v) = a (c v)
  p : ∀ j, W →ₗ[ℂ] M.V (M.γ (P j))
  conjugation : ∀ j v, p j (c v) = M.C (P j) (E v j)
  factors : ∀ j, RankOne.NormalizedPath (p j) ((LinearMap.proj j).comp E.toLinearMap)
    a (M.R (P j) (M.γ (P j))).toLinearMap

attribute [instance] ConjugateCharts.finite ConjugateCharts.add ConjugateCharts.mod

end EllipticRestriction

open EllipticRestriction

/-- The explicit diagonalization after (4) and the corresponding copies
in the character calculation (3). -/
def ConjugateCoordinatesStatement : Prop :=
  ∀ {G H D : Type u} [Group G] [Group H] [CommGroup D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    {θ : G ≃* G} (A : TwistExtension θ H D)
    (Y : Model.{u,v} H (.refl H)) (X : Model.{u,v} G θ)
    (L : ConjugateCharts A Y X),
    (∃ F : Y.J ≃ₗ[ℂ] (L.I → X.J),
      (∀ v j, F v j = L.e (L.M.R L.base (L.P j) (L.E v j))) ∧
      (∀ g v j, F (Y.J.representation (A.i g) v) j = X.J.representation g (F v j)) ∧
      ∀ v j, F (Y.J.representation A.t (Y.op v)) j = X.op (F v j)) ∧
    Copies A Y X (Fintype.card L.I)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.ConjugateCoordinatesStatement
