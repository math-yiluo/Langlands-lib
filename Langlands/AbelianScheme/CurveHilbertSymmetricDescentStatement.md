# Descent of symmetric families of morphisms to Hilbert schemes of points of a curve

`Langlands.AbelianScheme.CurveHilbertSymmetricDescentStatement` says that, for a
smooth proper geometrically connected curve `C` over a field `k`, a family of
morphisms on `d`-tuples of points of `C` that is natural in the base and
symmetric under permutations of the points factors uniquely through the
Hilbert scheme `Hilb^d_{C/k}`, also in the presence of a parameter scheme `S`.
In other words, `Hilb^d_{C/k} ×_k S` is the quotient of `C^d ×_k S` by the
symmetric group `S_d` acting on `C^d`, as far as morphisms to separated
`k`-schemes are concerned. The module states the proposition and does not
prove it.

## Statement

The universe is `u`. For

- a field `k`;
- a scheme `C` with `c : C ⟶ Spec k` smooth of relative dimension one,
  proper and geometrically connected (the instances
  `SmoothOfRelativeDimension 1 c`, `IsProper c`, `GeometricallyConnected c`);
- a natural number `d`, an object `H` of `Over (Spec k)` and a
  representation `e : (hilbertPresheaf c d).RepresentableBy H` of the
  Hilbert functor `Hilb^d_{C/k}` of the `weil-conjectures` package (closed
  subschemes of `C ×_k T` finite locally free of degree `d` over `T`, given
  by their ideal sheaves);
- objects `S` and `Z` of `Over (Spec k)`, with `Z` separated over `k`
  (the instance `IsSeparated Z.hom`);
- a family `G` assigning to every object `T` of `Over (Spec k)`, every
  family `x : Fin d → (T.left ⟶ C)` of `T`-points of `C` over `k`
  (`x i ≫ c = T.hom` for all `i`) and every `s : T ⟶ S` a morphism
  `G T x _ s : T ⟶ Z`, such that
  - (naturality) for every morphism `f : T' ⟶ T` in `Over (Spec k)`,
    `f ≫ G T x _ s = G T' (fun i ↦ f.left ≫ x i) _ (f ≫ s)`;
  - (symmetry) for every permutation `σ` of `Fin d`,
    `G T (x ∘ σ) _ s = G T x _ s`,

there is a unique morphism `Ψ : H ⊗ S ⟶ Z` in `Over (Spec k)` (`⊗` is the
cartesian product of `Over (Spec k)`, the fibre product over `k`) such that
for every `T`, `x`, `s` as above and every point `D` of
`Hilb^d_{C/k}(T)` whose ideal sheaf is the product over `i` of the ideal
sheaves of the graphs `curveGraphDivisor c (x i)` (module
`Langlands.AbelianScheme.CurveJacobianPair`),

```text
lift (e.homEquiv.symm D) s ≫ Ψ = G T x _ s.
```

The divisor `D` is the split divisor `Σᵢ [xᵢ]` on `C ×_k T`, and
`lift (e.homEquiv.symm D) s` is the `T`-point `(D, s)` of `H ×_k S`. Only
the values of `Ψ` at such points are prescribed; uniqueness says that they
determine `Ψ`.

By the Yoneda lemma, a natural family `G` is the same as a morphism
`g : C^d ×_k S ⟶ Z` (its value at the universal family of points of `C^d`
and the projection to `S`), and `G T x _ s` is the composite of
`(x₁, …, x_d, s) : T ⟶ C^d ×_k S` with `g`; symmetry of `G` is invariance of
`g` under `S_d` acting on the factor `C^d`. The statement is phrased with
families of points so that it needs neither a model of the fibre power `C^d`
nor the action of `S_d` on it.

## Mathematical origin

The statement combines the following results of J. S. Milne, *Jacobian
varieties* (registered as `milne-jacobian-varieties-1986-author-2021`).

1. Proposition 3.1 (PDF p. 9): for a variety `V` over `k` the symmetric
   power `V^(d)` exists, the map `π : V^d ⟶ V^(d)` is finite and surjective,
   `V^(d)` is the topological quotient of `V^d` by `S_d`, the ring of an
   open affine `U^(d)` is the ring of `S_d`-invariants of that of `U^d`, and
   every symmetric morphism `V^d ⟶ T` factors uniquely through `π`.
2. Theorem 3.13 and Remark 3.15 (PDF p. 13): for a complete smooth curve `C`
   the symmetric power `C^(d)` represents the functor of relative effective
   divisors of degree `d`, which is `Hilb^d_{C/k}`; by the proof of
   Theorem 3.13 the split divisor `Σᵢ [xᵢ]` corresponds to the composite
   `T ⟶ C^d ⟶ C^(d)` of the tuple `(x₁, …, x_d)` with `π`.

With a parameter scheme `S` the quotient property persists: on affine
pieces, taking `S_d`-invariants is the kernel of a `k`-linear map, so it
commutes with `⊗_k R` for every `k`-algebra `R` (every `k`-module is flat),
and `(A^{⊗d})^{S_d} ⊗_k R = (A^{⊗d} ⊗_k R)^{S_d}`. Hence `H ×_k S` is the
quotient of `C^d ×_k S` by `S_d` in the sense of Proposition 3.1(a), (b)
(Mumford, *Abelian varieties*, II.7 and III.11, cited there for the
details), and an `S_d`-invariant morphism `C^d ×_k S ⟶ Z` factors through
it. Uniqueness holds because `π × 𝟙_S : C^d ×_k S ⟶ H ×_k S` is finite,
flat and surjective, hence an epimorphism of schemes; the `weil-conjectures`
package supplies the finite locally free surjection `π`
(`exists_iteratedAddition_hilbertPresheaf_curve` in
`WeilConjectures/AlgebraicGeometry/Hilbert/CurvePower.lean`, which uses
geometric integrality of `C`, a consequence of smoothness and geometric
connectedness).

The statement is true without assuming `Z` separated, since the quotient of
Proposition 3.1 is a categorical quotient in all schemes. The hypothesis
`IsSeparated Z.hom` is kept because it is all that is needed for morphisms
to abelian varieties and it allows an alternative argument by fppf descent
along `π × 𝟙_S`: the relation `R = C^d ×_H C^d` is finite and flat over the
smooth `C^d`, hence Cohen–Macaulay, and generically reduced since `π` is
étale over the locus of divisors with distinct points, so `R` is reduced and
is the scheme-theoretic union of the graphs of the permutations of the
factors; this union description is compatible with the flat base change to
`S`, and an `S_d`-invariant morphism agrees on the two pullbacks to each
graph, hence (as `Z` is separated) on `R ×_k S`.

For `d = 0`, `Hilb^0_{C/k}` is `Spec k`, the family `G` is natural in
`(T, s)` alone, and `Ψ` is `G` evaluated at the projection `H ⊗ S ⟶ S`.
