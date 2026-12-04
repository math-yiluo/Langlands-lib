# Additivity and sharp comparison for geometric genus

`CurveGeometricGenusComponentsStatement` has two parts. Throughout, `k`
is a field and the structure morphism `p` to `Spec k` is proper.
`curveGeometricGenus p` is the dimension, over an algebraic closure
`k̄` of `k`, of the first structure-sheaf cohomology of the
normalization of the reduced base change of the scheme to `k̄`.

## Additivity over the components

Let `Y` be a reduced scheme, proper over `k`. Let `C₁, …, Cₙ` be
integral schemes, each of dimension one, with closed immersions
`fⱼ : Cⱼ → Y`. Suppose an enumeration `e` of the irreducible components
of `Y` satisfies `fⱼ(Cⱼ) = e(j)` for every `j`, so every component
occurs exactly once. Then the geometric genus of `Y` is the sum of the
geometric genera of the `Cⱼ`, each `Cⱼ` taken over `k` through
`fⱼ ≫ p`.

Every component has dimension one and `Y` is of finite type over `k`.
Hence two distinct components meet in finitely many closed points,
and so do their base changes to `k̄`. The normalization of the reduced
`k̄`-fibre of `Y` is therefore the disjoint union of the normalizations
of the reduced `k̄`-fibres of the `Cⱼ`.

## Comparison for an integral curve

Let `C` be an integral scheme of dimension one, proper over `k`. Its
ring of global functions `κ = Γ(C, 𝒪_C)` is a field, finite over `k`,
and `p` makes it a `k`-algebra. Write `h = dim_k H¹(C, 𝒪_C)` for the
arithmetic genus over `k` and `g` for the geometric genus. The
statement asserts three things.

1. `g ≤ h`.
2. If `κ/k` is not separable and `h > 0`, then `g < h`.
3. Suppose `g = h`, `κ/k` is separable, and the canonical morphism
   `C → Spec κ` has a section `z : Spec κ → C` whose image point has a
   regular local ring. Then `p` is smooth.

The first cohomology dimension over `k` is the degree `[κ:k]` times
`dim_κ H¹(C, 𝒪_C)`. The geometric genus is at most the separable
degree `[κ:k]ₛ` times that dimension. This gives the bound, and the
strict inequality when `κ/k` is inseparable and the cohomology is
nonzero.

For the third part, the regular `κ`-rational point implies geometric
integrality over `κ`. When `κ/k` is separable, the reduced `k̄`-fibre
is a disjoint union of `[κ:k]` proper geometrically integral curves.
Each of these curves and its normalization have global functions
`k̄`. Equality of the sums forces equality of the first cohomology on
each summand. A finite birational morphism of proper curves that is
surjective on global functions and preserves this dimension is an
isomorphism. So each summand is normal, hence smooth over `k̄`, and
`p` is smooth.

## Sources

- The Stacks Project, *Algebraic Curves*, version ed88ff78,
  Lemma 18.1 (tag 0CE1, p. 38) for additivity, and Lemmas 18.4 and
  18.5 (tags 0CE4 and 0CE5, p. 39) for the normalization criterion on
  proper curves and the separable-degree bound with `κ = H⁰(C, 𝒪_C)`.
  [Section 18](https://stacks.math.columbia.edu/tag/0CE0)
- The Stacks Project, *Semistable Reduction*, version ed88ff78,
  equations (11.9.1) and (11.9.2) and the component smoothness
  argument in Lemma 11.10 (tags 0CEB, 0CEC and 0CEE, pp. 44–45).
  [Lemma 11.10](https://stacks.math.columbia.edu/tag/0CEE)
