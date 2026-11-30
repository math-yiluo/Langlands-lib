# Étale multiplication on smooth commutative group schemes

The module `Langlands.GroupScheme.SmoothMultiplicationEtale` proves that multiplication by a
natural number `n` on a commutative group scheme `G` over a scheme `S` is étale when `G` is
smooth over `S` and `n` is invertible on `S`. The Library's
`Langlands.AbelianScheme.multiplication_etale` (module `Langlands.AbelianScheme.MultiplicationEtale`)
proves this for abelian schemes; its argument uses only smoothness of the structure morphism,
and this module runs the same argument for an arbitrary smooth commutative group object of
`Over S`.

## Declarations

Throughout, `G : Grp (Over S)` with `[IsCommMonObj G.X]`, and `n : ℕ`. Multiplication by `n` is
`Langlands.GroupScheme.multiplication G (n : ℤ)` (module `Langlands.AbelianScheme.Multiplication`),
the `n`-th power of the identity in the group of endomorphisms; the statements concern its
underlying morphism of schemes `(multiplication G (n : ℤ)).hom.hom.left`.

- `multiplication_locallyOfFinitePresentation_of_lfp`: if `G.X.hom` is locally of finite
  presentation, so is multiplication by `n`.
- `multiplication_etale_of_smooth`: if `G.X.hom` is smooth and the image of `n` in `Γ(S, ⊤)` is a
  unit, multiplication by `n` is étale.

## Proofs

*Finite presentation.* Multiplication by `n` lies over `S`, so its composite with `G.X.hom` is
`G.X.hom`, which is locally of finite presentation.
`Langlands.AlgebraicGeometry.locallyOfFinitePresentation_of_comp` (module
`Langlands.AbelianScheme.TorsionFiniteEtale`) cancels `G.X.hom`, which is locally of finite
type.

*Étaleness.* Étaleness of a morphism of schemes is checked on affine opens
(`HasRingHomProperty.iff_exists_appLE`): for every point `x` of `G` it suffices to find affine
opens `U` and `V ∋ x` with `V` mapped into `U` such that the ring map
`Γ(G, U) → Γ(G, V)` is étale. Write `f` for multiplication by `n`.

1. Choose an affine open `S₀` of `S` containing the image of `x`, then affine opens `U` and `W`
   of `G` over `S₀` containing `f(x)` and the image of `x` under the constant map `1`, and an
   affine open `V ∋ x` inside `f⁻¹(U) ∩ 1⁻¹(W)`. All of them lie over `S₀`.
2. The image of `n` in `Γ(S, S₀)` is a unit, by restriction from `Γ(S, ⊤)`.
3. Smoothness of `G.X.hom` makes `Γ(G, V)` a smooth `Γ(S, S₀)`-algebra.
4. `Langlands.AlgebraicGeometry.MultiplicationChart.formallyEtale` (module
   `Langlands.AbelianScheme.MultiplicationEtale`), applied with the identity
   `x ≫ f = x ^ n` on points (`Langlands.GroupScheme.points_multiplication`), shows that
   `Γ(G, U) → Γ(G, V)` is formally étale. This chart lemma is stated for any commutative group
   object `M` of `Over S` and an endomorphism acting on points as the `n`-th power, with `n` a
   unit on the base chart and the source chart formally smooth. It verifies the unique
   lifting property along square-zero thickenings. For existence it lifts a point by formal
   smoothness and corrects it by an `n`-th root of the resulting infinitesimal error. For
   uniqueness it uses that an infinitesimal point killed by `n` is trivial. Both facts about
   infinitesimal points come from the Library's infinitesimal-kernel results, with `n` a
   unit.
5. Finite presentation of `f` makes `Γ(G, U) → Γ(G, V)` of finite presentation. Formally étale
   and of finite presentation is étale.

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.
