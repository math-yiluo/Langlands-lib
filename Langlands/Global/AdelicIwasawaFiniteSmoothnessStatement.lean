import Langlands.Global.AdelicIwasawaHeight
import Langlands.Automorphic.GroupSchemeInvariantForms

/-! # Smoothness of `K_∞`-finite functions that are smooth along an Iwasawa subgroup

Let `p : P → G` be a closed subgroup and `K` a maximal compact subgroup of `G(𝔸)` with
`P(𝔸) K = G(𝔸)`. A continuous function `f` on `G(𝔸)` that is right invariant under an open
subgroup of `G(𝔸_f)`, finite under `K_∞ = K ∩ G(𝔸_∞)`, and smooth along `P(𝔸_∞)` after every
right translation by `K` (that is, `q ↦ f(p(q) k)` is smooth in the archimedean variable of
`q ∈ P(𝔸)`) is smooth on `G(𝔸)` in the sense of Mœglin–Waldspurger I.2.5. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

/-- **Smoothness from smoothness along an Iwasawa subgroup.** Let `G` be a smooth affine group
over a number field `F`, `p : P → G` a closed subgroup and `K` a maximal compact subgroup of
`G(𝔸)` with `P(𝔸) K = G(𝔸)`. Let `f : G(𝔸) → ℂ` be continuous, right invariant under an open
subgroup of `G(𝔸_f)`, and such that its right translates under `K_∞ = K ∩ G(𝔸_∞)` span a
finite-dimensional space. Suppose that for every `k ∈ K` and every `b ∈ P(𝔸_f)` the function
`a ↦ f(p(a, b) k)` on `P(𝔸_∞)` is plot-smooth. Then `f` is smooth: continuous, plot-smooth in
the archimedean variable at every finite point, and of finite level. -/
def IwasawaFiniteSmoothnessStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left]
    (K : Subgroup (AdelicGroupPoints F G)),
    IsIwasawaCompact p K →
    IsMaximalCompactSubgroup F G K →
    ∀ {d : ℕ}, SmoothOfRelativeDimension d G.X.hom →
    ∀ f : AdelicGroupPoints F G → ℂ,
      Continuous f →
      (∃ L : Subgroup (FiniteAdelicGroupPoints F G),
        IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
          ∀ l ∈ L, ∀ g : AdelicGroupPoints F G, f (g * ofFinite F G l) = f g) →
      IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom) f →
      (∀ k ∈ K, ∀ b : FiniteAdelicGroupPoints F P,
        functionInfiniteSlice F P (fun q => f (map F P G p q * k)) b ∈
          InfinitePlotSmoothFunctions F P) →
      IsAdelicSmoothFunction F G f

end Langlands.Global
