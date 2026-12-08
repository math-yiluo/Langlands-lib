import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms

/-! # Holomorphic germs vanishing on a reduced closed subscheme -/

open AlgebraicGeometry CategoryTheory Filter Topology

namespace Langlands.Cohomology.ArtinComparison

/-- Analytic Nullstellensatz for a reduced closed subscheme `X` of a complex scheme `P` locally
of finite type: a function on the complex points of `P`, complex analytic at `y` and vanishing on
the complex points of `X` near `y`, is near `y` a combination, with coefficients complex analytic
at `y`, of the values of finitely many regular functions on a Zariski open containing `y` that
vanish on `X`. This is Serre, GAGA, n° 6, Proposition 4, in the scalar-function model of
holomorphic germs given by `IsComplexAnalyticAt`. -/
def ClosedImmersionVanishingGermsStatement : Prop :=
  ∀ (X P : Over (Spec (.of ℂ))) [IsReduced X.left] [LocallyOfFiniteType P.hom] (i : X ⟶ P),
    IsClosedImmersion i.left → ∀ (h : complexPoints P → ℂ) (y : complexPoints P),
      IsComplexAnalyticAt h y →
      (∀ᶠ z in 𝓝 y, z ∈ Set.range (complexPointMap i) → h z = 0) →
      ∃ (U : P.left.Opens) (_ : y ∈ complexZariskiOpen P U) (m : ℕ)
        (a : Fin m → Γ(P.left, U)) (g : Fin m → complexPoints P → ℂ),
        (∀ k, i.left.app U (a k) = 0) ∧ (∀ k, IsComplexAnalyticAt (g k) y) ∧
          h =ᶠ[𝓝 y] fun z => ∑ k, g k z * complexLocalValue P U (a k) z

end Langlands.Cohomology.ArtinComparison
