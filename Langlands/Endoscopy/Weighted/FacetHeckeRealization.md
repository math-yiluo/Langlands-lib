# Realizing the generic Iwahori–Hecke algebra and Bernstein's module in one field

`Langlands.Endoscopy.Weighted.FacetHeckeRealization` states, in one realization over one
nonarchimedean local field, how the field-free Iwahori–Hecke algebra `t.Hecke v₀ c₀ A` and
Bernstein's module of `FacetIwahoriHecke` are realized by functions on the rational points of
the chart group. The source is Waldspurger 2009 (*Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59), §4.4. It cites
Cartier [4], Theorem 3.6, for the algebra isomorphism and Rogawski [9] for the
principal-series calculation for the general linear group. The Iwahori–Matsumoto
presentation and Borel's connected Iwahori theory are related background. Both
declarations here are statements (`Prop`-valued definitions).

## Common hypotheses

Both statements use one nonarchimedean local field `F`, a finite residue field `k`,
the field and tame frames with grading `P`, and `Y : Inherited t S W v₀ e P` with
its special base `Y.base` at `v₀`. They assume `t.Position v₀`,
`WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`, as in
`FibreLawStatement`. The frame `e : V ≃ₗ[ℝ] RealCocharacters D` on a finite-dimensional
real inner product space must satisfy `t.Invariant e`. Thus the Weyl group of `R`
and the descent action preserve the transported Euclidean metric.

Throughout, `rationalPoints Y.C.G` carries its local-field topology
(`rationalPointTopology`), which makes it a Hausdorff topological group, and the Borel
σ-algebra. Take a regular position `c₀` whose alcove `φ` has `v₀` in its closure.
Waldspurger's `I^d = G_{d,φ}` is `Y.C.alcoveFixer t c₀`, the full pointwise fixer
of this alcove. It can be strictly larger than the connected Iwahori subgroup of
Kaletha–Prasad and strictly smaller than `Y.C.fixer c₀` (§3.7). For example, in
split `PGL₂` the midpoint symmetry exchanges the vertices. It gives a separate
length-zero double coset here. A connected-Iwahori proof would need to pass to
the full bounded subgroup of the minimal Levi and quotient the indexing group by
the kernel of its apartment action. Both statements use the chart group directly.

## The Iwahori–Hecke algebra of a full fixer

`IwahoriHeckeCornerStatement` asserts the existence of an open subgroup `K` with
underlying subgroup `Y.C.alcoveFixer t c₀` and a proof `hK` that it is compact.
For every Haar measure `dg` there is an isomorphism of `ℂ`-algebras

`φ : t.Hecke v₀ c₀ ℂ ≃ₐ[ℂ] HeckeAlgebra.Corner dg K hK`

onto the convolution algebra of `K`-biinvariant test functions (the corner of
`Langlands.Representation.Hecke.Corner`, whose unit is `1_K / vol(K)`), such that
`φ (T_n) = HeckeAlgebra.Corner.doubleCoset K hK dg g = 1_{K g K} / vol(K)` for every element
`n` of the Iwahori–Weyl group and every lift `g` of `n` (`Y.C.Lifts t n g`).

The generic algebra is presented by the Iwahori–Matsumoto relations (`T_1 = 1`,
`T_n T_{n'} = T_{n n'}` when lengths add, `(T_s + 1)(T_s − q_s) = 0` for reflections of length
one), so the statement says that the elements `1_{K g K} / vol(K)` satisfy these relations
and, together with `IwahoriBruhatStatement` and `IwahoriWeylLiftStatement`, identifies
the double-coset basis of the corner indexed by `K\G/K` with the standard elements
indexed by `t.iwahoriWeyl v₀`. The normalization by `vol(K)` makes the structure constants
independent of the Haar measure, which is why the statement holds for every `dg`.

The compact-open conclusion is included because the corner requires it. The
intersection defining the pointwise fixer is closed inside a compact point fixer.
For openness one can use finitely many incident points spanning the closure of
the alcove modulo central directions, since the inequalities defining preservation
of the geometric bounds are affine in the position. Central directions do not
affect these bounds. This is the extra geometric step beyond openness of each
individual point fixer.

## Bernstein's module as Iwahori invariants of the principal series

`BernsteinRealizationStatement`. Let `c₀` be adapted to the parabolic roots `q`
(`t.Adapted v₀ c₀ q`), let `J : Y.Parabolic T q`, `K := Y.C.alcoveFixer t c₀` and `dg` a Haar
measure. Write `𝒜 = t.Heights e T`, the real group algebra of the common flat of `T`, `X^H`
for its basis elements and `H(g) = J.heightVector g` for the Iwasawa height of `J`. Then there
is an `𝒜`-linear map

`Ψ : t.Hecke v₀ c₀ 𝒜 →ₗ[𝒜] (rationalPoints Y.C.G → 𝒜)`

with the following properties.

1. `Ψ h = 0` exactly when `h` lies in Bernstein's left ideal `t.bernsteinIdeal v₀ c₀ e T`;
   thus `Ψ` induces an injective map from Bernstein's module `E`;
2. every `Ψ h` is right `K`-invariant;
3. for every lift `g₀` of `n`, `Ψ (T_n h) = π(T_n) (Ψ h)`, where
   `π(T_n) f (g) = vol(K)⁻¹ ∫_{K g₀ K} f(g z) dz`, stated coefficient by coefficient in `𝒜`
   (the integrals are real integrals of the coefficient at `X^H`). This is the action of
   `1_{K g₀ K} / vol(K)` by `f ↦ ∫ φ(z) f(· z) dz`, a left action of the convolution algebra;
4. `Ψ (∑_{w ∈ W₀} T_w) = (g ↦ X^{H(g)})`, the spherical function of the height of `J`, with
   `W₀ = t.Spherical v₀` the stabilizer of `v₀` (`t.sphericalSum`);
5. `Ψ h 1 = t.bernsteinForm v₀ c₀ e T h`. Every class in the quotient admits unique
   finitely supported coordinates over `𝒜` in the family indexed by `W₀`. This ensures
   that the coefficient at the identity used in `bernsteinForm` is defined uniquely.
6. There exists a minimal rational parabolic `Q₀ : LocalParabolic Y.base.model i₀`
   with its own Levi embedding `i₀`, contained as a subgroup functor in the parabolic
   of `J` and meeting the base compact `Y.base.model.integralPoints` inside `K` on
   rational points. The image of `Ψ` is exactly the space of right `K`-invariant
   functions `f` with `f(p g) = X^{H(p)} f(g)` for `p ∈ Q₀(F)`.
   `Ψ(1)` is supported on `Q₀(F) K` and takes value one at one.

The last set is the space of `K`-invariants of the unramified principal series induced from
`Q₀` with the character `p ↦ X^{H(p)}` (unnormalized induction, functions transforming
on the left). Right invariance under the open subgroup implies local constancy.
The minimal parabolic is obtained geometrically from the chamber of `c₀ − v₀`.
Its Levi can be strictly smaller than `Y.M.G`. The compact intersection condition
comes from the positive root groups and the bounded part of this minimal Levi.
This version of Waldspurger §4.4 records the projection to the flat of `T`.
Specializing `X^H` by a character of that flat covers inducing characters factoring
through this height. For normalized induction the modulus half-power is included
in the total character being specialized. General minimal-Levi parameters require
the full minimal-Levi flat.

## Translation heights and normalization

In the derivation choose `Q₀` from the indicated chamber with Levi the centralizer
of the chart's maximal split torus. For a translation `a` by `l`, the exponent in
the defining ideal is the orthogonal
projection `t.flatHeight e T l`. The exponent in the principal series is the actual
height `J.heightVector gₐ` of a translation lift `gₐ` in the minimal Levi. The latter
is determined by applying the inverse of the bijection `J.L.eval t e` to the
Iwasawa height. These two descriptions agree under the common metric hypothesis.
Indeed the restriction of each rational character of `J.L.G` is fixed by descent
and the Weyl group of `T`. By `t.Invariant e` its representing vector for the inner
product is fixed by both actions, hence lies in `t.flat e T`. Orthogonal projection
onto that flat therefore preserves evaluation on this character. The resulting
pairing with `l` is minus the order of the character on `gₐ`, since the minimal
Levi lies in the Levi of `J` and `l` is its valuation displacement. This is also
the character value of `J.Q.height gₐ`. Injectivity of `J.L.eval t e` gives the
claimed equality. Write `H(a)` for this common exponent.

Put `f₁ = Ψ(1)`. By 3,
`Ψ (T_{n_1} ⋯ T_{n_r}) = π(T_{n_1}) ⋯ π(T_{n_r}) f₁`, and 1 gives
`π(T_a) f₁ = X^{H(a)} f₁` for translations `a` dominant for the roots positive
on `c₀ − v₀` (the generators of the ideal). For `Q₀` as in 6, take
the cosets `u a K` in `K a K / K`, with `u` from the opposite root groups in `K`.
Indeed `a` weakly contracts these groups for the displacement sign in
`FacetIwahoriHecke`. The representatives `u` run modulo the corresponding contracted
subgroups. Only `a K` meets `Q₀(F) K`, since membership forces `a⁻¹ u a` into the
opposite part of `K` by Iwahori factorization. Thus the function `f₁` supported on `Q₀(F) K` with
`f₁(p z) = X^{H(p)}` (`p ∈ Q₀(F)`, `z ∈ K`) gives exactly `X^{H(a)}` at one after
applying `π(T_a)`. At the other finite Weyl representatives there is no contribution,
since `n_w u a` lies in `Q₀(F) n_w U⁻(F)` for the opposite radical `U⁻`.
The opposite Bruhat cells for `w ≠ 1` are disjoint from `Q₀(F) U⁻(F)`, which contains
`Q₀(F) K` by Iwahori factorization.
The original function has
value `1` at `1`, the operators `π(T_w)` for `w ∈ W₀ ∖ {1}` give it value `0` at `1`, and
`∑_{w ∈ W₀} π(T_w) f₁ = π(1_{K₀} / vol K) f₁ = X^{H(·)}` for the base compact
`K₀ = ⋃_{w ∈ W₀} K n_w K`, by the Iwasawa decomposition `G = Q₀(F) K₀` and
`Q₀(F) ∩ K₀ ⊆ K`. The values `π(T_w) f₁ (n_{w'})`, `w, w' ∈ W₀`, vanish unless `w' = w⁻¹`,
where they are `1`. Indeed in the compact group, `Q₀(F) K ∩ K₀ = K`, so precisely the
coset `n_{w'}⁻¹ K` can contribute. Thus `Ψ` carries the basis `(T_w)_{w ∈ W₀}` of `E` to the basis of the
invariants given by the cells `Q₀(F) n_w K`. These are the properties used in the proof of
Waldspurger's Proposition 4.5, as recorded in `HeckeFormulaStatement`.
