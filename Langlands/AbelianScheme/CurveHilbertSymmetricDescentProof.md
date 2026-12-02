# Proof that symmetric families descend to Hilbert schemes of points of a curve

`Langlands.AbelianScheme.curveHilbertSymmetricDescent` proves
`Langlands.AbelianScheme.CurveHilbertSymmetricDescentStatement`. Let `c : C ⟶ Spec k`
be a smooth proper geometrically connected curve over a field and `H` a
`k`-scheme representing `Hilb^d_{C/k}`. Let `S` and `Z` be `k`-schemes with `Z`
separated. Then a family `G T x s : T ⟶ Z` of morphisms, natural in `T` and
symmetric in the `d` points `x`, factors uniquely through a morphism
`Ψ : H ×_k S ⟶ Z`. The value of `Ψ` at `(Σᵢ [xᵢ], s)` is `G T x s`.

## Lean proof

### The covering

The curve `C` is geometrically integral
(`GeometricallyIntegral.of_smooth_of_geometricallyConnected`). The theorem
`AlgebraicGeometry.exists_iteratedAddition_hilbertPresheaf_curve` of the
`weil-conjectures` package
(`WeilConjectures/AlgebraicGeometry/Hilbert/CurvePower.lean`) gives a finite,
flat, surjective morphism `π : C^d ⟶ H` over `k`. It sends every `T`-point `p`
of `C^d` to the divisor with ideal sheaf `fiberPowerGraphSum c p`. This ideal
sheaf is the product of the graph ideals of the coordinates of `p`
(`fiberPowerGraphSum_eq_prod`, module
`Langlands.AbelianScheme.CurveFiberPowerCoordinates`). The base change
`π ▷ S : C^d ×_k S ⟶ H ×_k S` is a pullback of `π` by `IsPullback.of_right`.
Both the outer rectangle and the right square are pullback squares.

```text
C^d ×_k S ──π ▷ S──▶ H ×_k S ──▶ S
    │                  │         │
    ▼                  ▼         ▼
   C^d ──────π──────▶  H ──────▶ Spec k
```

Thus `π ▷ S` is flat, quasi-compact and surjective, hence an effective
epimorphism of schemes (Mathlib's instance in
`Mathlib/AlgebraicGeometry/Sites/Fpqc.lean`, Stacks Project, Tag 023Q).

### The morphism to descend

Let `g : C^d ×_k S ⟶ Z` be the value of `G` at
the coordinates of the first projection `C^d ×_k S ⟶ C^d` and at the second
projection to `S`. To descend `g` along `π ▷ S` it suffices that `g`
coequalizes the two projections `q₁, q₂` of
`P = (C^d ×_k S) ×_{H ×_k S} (C^d ×_k S)`. Any pair `a, b : W ⟶ C^d ×_k S`
with `a ≫ (π ▷ S) = b ≫ (π ▷ S)` factors through `P`. By naturality,
`qⱼ ≫ g` is the value of `G` at the coordinates of the `T`-point
`pⱼ = qⱼ ≫ fst` of `C^d`, with `T = P`, and at `qⱼ ≫ snd`. The two points
`q₁ ≫ snd` and `q₂ ≫ snd` of `S` agree, and `p₁ ≫ π = p₂ ≫ π`.

### Agreement on the kernel pair

The following lemmas are in `Langlands.AbelianScheme.CurveHilbertSymmetricDescent`.

- By `G_eq_on_open`, if `W ⊆ T` is open and `W.ι ≫ yⱼ = W.ι ≫ x_{σ j}` for a
  permutation `σ`, then `G T x s` and `G T y s` agree on `W`. By naturality
  both restrict to the values of `G` at the restricted families, and these
  agree by symmetry.
- `G_eq_of_prod_eq` gives `G T x s = G T y s` when the graph ideals of `x` and
  `y` have the same product and the graph points of the `xᵢ` are pairwise
  different at every point of a scheme-theoretically dense open `V ⊆ T`.
  Each point of `V` has a neighbourhood on which `y` is a
  permutation of `x`, by the local permutation lemma `exists_perm_open_eq`
  (module `Langlands.AbelianScheme.CurveGraphProductLocal`). By
  `G_eq_on_open` the two morphisms agree on these neighbourhoods, hence on
  `V`. As `Z` is separated over `k`, two `k`-morphisms that agree on a
  scheme-theoretically dense open subscheme are equal. This is
  `AlgebraicGeometry.ext_of_isSchemeTheoreticallyDominant` of the
  `weil-conjectures` package
  (`WeilConjectures/Mathlib/AlgebraicGeometry/Morphisms/SchemeTheoreticallyDominant.lean`,
  Stacks Project, Tag 01RH).
- `G_eq_of_comp_eq` shows that `G` takes the same value on the coordinates of
  `p, q : T ⟶ C^d` if `p ≫ π = q ≫ π` and `p` is flat. The ideal sheaves
  `fiberPowerGraphSum c p` and `fiberPowerGraphSum c q` come from the same
  divisor under the representation `e`.
  So the graph ideals have the same product. Take for `V` the preimage under
  `p` of `fiberPowerDistinctLocus c d` (module
  `Langlands.AbelianScheme.CurveFiberPowerDistinctLocus`). The inclusion of
  that locus is scheme-theoretically dominant, and quasi-compact because
  `C^d` is locally noetherian. So its base change along the flat `p`, the
  inclusion of `V`, is scheme-theoretically dominant
  (`IsSchemeTheoreticallyDominant.of_isPullback`). At the points of `V` the
  graph points of the coordinates of `p` are pairwise different
  (`graphSection_ne_of_comp`). `G_eq_of_prod_eq` applies.

On `P` the first coordinate morphism `p₁ = q₁ ≫ fst` is flat. It is the
composite of a base change of the flat `π ▷ S` and of the projection
`C^d ×_k S ⟶ C^d`, a base change of `S ⟶ Spec k`, which is flat because `k`
is a field. So `G_eq_of_comp_eq` gives `q₁ ≫ g = q₂ ≫ g`.

### Existence

The morphism `Ψ` is the descent of `g` along `π ▷ S`
(`EffectiveEpi.desc`), so `(π ▷ S) ≫ Ψ = g`. Let `x`, `s` and a point `D` of
`Hilb^d_{C/k}(T)` be given, where the ideal sheaf of `D` is the product of the
graph ideals of the `xᵢ`. Let `p = fiberPowerTuple c d x _` be the `T`-point
of `C^d` with coordinates `x`. Then `D` corresponds to `p ≫ π` under `e`.
Hence `(D, s) = (p, s) ≫ (π ▷ S)` and
`(D, s) ≫ Ψ = (p, s) ≫ g = G T x s` by naturality.

### Uniqueness

Let `Ψ'` satisfy the property. Apply it at
`T = C^d ×_k S`, at the coordinates of the first projection, at the second
projection, and at the divisor of `fst ≫ π`. This gives
`(π ▷ S) ≫ Ψ' = g = (π ▷ S) ≫ Ψ`, so `Ψ' = Ψ` because `π ▷ S` is an
epimorphism.

## Sources

The statement comes from J. S. Milne, *Jacobian varieties*, Proposition 3.1
and Theorem 3.13 (registered as
`milne-jacobian-varieties-1986-author-2021`). See the page of the statement
module for the connection to symmetric powers. The Lean proof combines
fpqc descent of morphisms (Stacks Project, Tag 023Q) with the
extension of equalities of morphisms to a separated target from a
scheme-theoretically dense open subscheme (Stacks Project, Tag 01RH).
