# A rational orbit point on the invariant divisor

## Setting

Let `k` be a field, with no further hypothesis, and `S = Spec k`. Let
`G` be a group scheme over `S` with smooth structure morphism and connected
underlying space. Let `Z` be an integral separated scheme over `S` and
`B : GroupTranslationChart G Z` a common nonempty open chart of `G` and
`Z`. As in `Langlands.GroupScheme.GroupTranslationChart`, the maximal
translation `G ×ₖ Z ⇢ Z` extending left multiplication on the chart has
domain `B.domainOver B`, with open immersion `B.domainInclusion B` into
`G.X ⊗ Z` and morphism `B.actionHom B` to `Z`.

The proposition `DivisorOrbitPointStatement B` is defined in this
generality. Algebraic closedness of `k` is a hypothesis of the theorem
`exists_divisorOrbitPoint` only.

## `DivisorOrbitPointStatement`

`DivisorOrbitPointStatement B` is the proposition that there are a point
`z` of `Z`, a `k`-point `x : 𝟙_ (Over S) ⟶ Z` and a `k`-point
`w : 𝟙_ (Over S) ⟶ B.domainOver B` such that

- the local ring of `Z` at `z` has Krull dimension one;
- `z` is not the generic point of `Z`;
- `w ≫ B.domainInclusion B = lift 1 x` and `w ≫ B.actionHom B = x`, so
  translation by the unit is defined at `x` and has value `x`;
- for every point `v` of the maximal domain whose second coordinate is
  the point `x`, the value of the translation at `v` lies in the closure
  of `z`.

The last condition applies to all scheme points `v` of the domain over
`x`, rational or not. Applied to the point of `w` it shows that `x` lies
in the closure of `z`. So `x` is a rational point of the height-one
closed set `closure {z}` at which the unit acts, and every defined
translate of `x` stays in that closed set.

## `exists_divisorOrbitPoint`

Assume in addition that the field `k` is algebraically closed, that `Z`
is locally of finite type over `k`, and that
`TranslationDivisorInvariant B` holds (module
`Langlands.GroupScheme.DivisorialTranslationInvariance`): there are a
point `z` of `Z` with local ring of Krull dimension one and a point `u`
of the maximal domain such that both `B.domainInclusion B` and the
inverse-translation pair `(g, y) ↦ (g⁻¹, g · y)` send `u` to the generic
point of the fiber of `G ×ₖ Z ⟶ Z` over `z`. Then
`exists_divisorOrbitPoint` proves `DivisorOrbitPointStatement B`, with
the same `z`.

Proof. Let `L` be the set of points of the maximal domain

- whose second coordinate lies in the closure of `z`, and
- whose image under the inverse-translation pair lies again in the
  maximal domain.

The first condition is closed and the second is open, so `L` is locally
closed. It contains `u`, so it is nonempty.

The group `G` is smooth over `k` and `Z` is locally of finite type over
`k`, so `G ×ₖ Z` and its open subscheme `B.domainOver B` are locally of
finite type over `k`. Hence the domain is a Jacobson space, and the
nonempty locally closed set `L` contains a point `q` that is closed in
the domain. A closed point of a scheme locally of finite type over the
algebraically closed field `k` has residue field `k`, so `q` is the
image of a `k`-point `t` of the domain (`pointOfClosedPoint`). This is
where local finite type and algebraic closedness are used: without
either of them a closed point need not be rational.

Write `t = (g, x)` with `g` a `k`-point of `G` and `x` a `k`-point of
`Z`. Translation of `(g, x)` is defined, and translation of
`(g⁻¹, g · x)` is defined because `q` lies in `L`. The
constant-parameter composition law `action_mul_const` of
`Langlands.GroupScheme.RationalTranslationConstantComposition` shows
that translation of `(g⁻¹ g, x) = (1, x)` is defined. Its value is `x`
by the unit law `action_unit` of
`Langlands.GroupScheme.RationalTranslationLaws`. This gives `w`.

The point `z` is not generic, since the local ring at the generic point
is a field, of Krull dimension zero. Finally the second coordinate `x`
of `q` lies in the closure of `z`, so
`translation_preserves_divisor_closure` shows that every defined
translation with second coordinate `x` has value in the closure of `z`.

## Source

J. S. Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic
Groups*, [arXiv:1311.6060v2](https://arxiv.org/abs/1311.6060v2), §4,
proof of Proposition 4.1, p. 8. For varieties over an algebraically
closed field, Milne has a divisor `D` to which the rational action
restricts. He uses the birational involution `(g, x) ↦ (g⁻¹, g · x)` of
`G × D` to find a pair `(g₀, P)` with `g₀ · P` and `g₀⁻¹ · (g₀ · P)`
both defined, and concludes that `e · P` is defined and equals `P`.

The proposition `DivisorOrbitPointStatement` is stated for a charted
model over an arbitrary field. The theorem `exists_divisorOrbitPoint` is
derived from Milne's selection for a charted model locally of finite
type over an algebraically closed field, with the invariant divisor
given by the generic-point condition `TranslationDivisorInvariant`.
