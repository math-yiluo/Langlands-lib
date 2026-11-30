# Proof of the rank bound for the Tate module of a commutative algebraic group

`Langlands.AbelianScheme.commutativeChevalleyTateRank.{u}` proves
[`Langlands.AbelianScheme.CommutativeChevalleyTateRankStatement.{u}`](CommutativeChevalleyTateRankStatement.md).

Let `k` be algebraically closed and `ℓ` a prime with `(ℓ : k) ≠ 0`. Let `G` be a smooth
connected quasi-compact commutative group over `k` of relative dimension `n`, and
`q : G → B` a smooth surjective homomorphism onto an abelian variety of dimension `a` whose
kernel `K` is smooth, affine and connected. Write `V_ℓ(X)` for
`GroupScheme.Tate.PrimeAdic.Rational X (Over.mk (𝟙 _)) ℓ`. The theorem shows that `V_ℓ(G)`
is finite dimensional, that `dim V_ℓ(G) ≤ n + a`, and that equality forces `K` to be a torus.

The proof follows the rank count of SGA 7 I, Exposé IX, (2.1.8)–(2.1.11), with one change.
It uses only the left exactness of Tate modules, `0 → T_ℓ(K) → T_ℓ(G) → T_ℓ(B)`, and
therefore gets an inequality rather than the equality `dim V_ℓ(G) = μ + 2a`. The inequality
is all the statement asks for. The divisibility of `K(k)` and the surjectivity of
`T_ℓ(G) → T_ℓ(B)` are not used.

## Structure of the kernel

`K` is commutative, so it satisfies `IsNilpotentGroupScheme`
(`Langlands.GroupScheme.isNilpotentGroupScheme_of_isCommMonObj`: its group of geometric points is commutative).
Since `k` is perfect, `GroupScheme.nilpotentPerfectFieldProduct` gives an isomorphism of
group schemes `e : K ≅ U ⊗ T`. Here `U` is smooth, affine, connected and unipotent, and `T`
is a torus. Over the separably closed `k`, `GroupScheme.toriAreSplit_of_isSepClosed` splits
the torus: `e' : T ≅ 𝔾_m^I = splitTorus (Spec k) I` for a finite type `I`.

## The Tate module of the kernel

`unipotent_point_eq_one`: a `k`-point `z` of the unipotent group `U` with `z ^ N = 1`, where
`(N : k) ≠ 0`, is trivial. This is the injectivity half of
`GroupScheme.unipotentPowerBijective` (Milne 2017, Lemma 15.2). The base change of `z` to
`AlgebraicClosure k` is trivial by that result. Base change along
`Spec (AlgebraicClosure k) → Spec k` is an epimorphism, since `k` is algebraically closed
and the map is an isomorphism, so `z` itself is trivial.

`point_eq_one_of_coordinates`: let `s` be a `k`-point of `K` with `s ^ N = 1`, `(N : k) ≠ 0`,
and suppose all `𝔾_m`-coordinates of its image in `𝔾_m^I` are trivial. Then `s = 1`. The
image of `s` in `𝔾_m^I` is trivial, because `splitTorus.pointsEquiv` identifies points of
`𝔾_m^I` with families of units. So the `T`-component of `e(s)` is trivial. The `U`-component
of `e(s)` is an `N`-torsion point of `U`, hence trivial by `unipotent_point_eq_one`. Then
`e(s) = 1`, so `s = 1`.

`kernel_rational_bound`: `V_ℓ(K)` is finite dimensional of dimension at most `|I|`. The
homomorphisms `f_i : K → 𝔾_m` (the coordinates of `K → T → 𝔾_m^I`) satisfy the hypothesis
of `GroupScheme.Tate.PrimeAdic.map_pi_injective`, by `point_eq_one_of_coordinates` with `N = ℓ^m`. They
therefore induce an injection `T_ℓ(K) → ∏_{i ∈ I} T_ℓ(𝔾_m)`. Each factor is isomorphic to
`ℤ_ℓ` (`GroupScheme.Tate.PrimeAdic.nonempty_gm_integralEquiv`), giving an injection
`T_ℓ(K) → (I → ℤ_ℓ)`. Since `ℚ_ℓ` is flat over `ℤ_ℓ`,
`finiteDimensional_baseChange_of_injective` and `finrank_baseChange_pi` give the bound.

## The Tate modules of `B` and `G`

`(ℓ : Γ(Spec k, ⊤))` is a unit, since its image under `Γ(Spec k, ⊤) ≃+* k` is the nonzero
`(ℓ : k)`. `AbelianScheme.Tate.PrimeAdic.geometricPrimeAdicRank` applied at the point `𝟙 (Spec k)` then
shows that `V_ℓ(B)` is finite dimensional of dimension `2a`.
`GroupScheme.Tate.PrimeAdic.map_kernelι_exact` gives the exactness of
`T_ℓ(K) → T_ℓ(G) → T_ℓ(B)` at `T_ℓ(G)`. With flatness of `ℚ_ℓ`,
`finiteDimensional_baseChange_of_exact` shows that `V_ℓ(G)` is finite dimensional with

`dim V_ℓ(G) ≤ dim V_ℓ(K) + dim V_ℓ(B) ≤ |I| + 2a`.

## Dimensions

`Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension` provides constant relative
dimensions: `d` for `q` (its source `G` is connected), `λ` for `U`, and `r` for `𝔾_m^I`.

- The structure morphism of `G` factors as `q` followed by that of `B`. It is therefore
  smooth of relative dimension `d + a`. `GroupScheme.RelativeRoot.relativeDimension_eq`
  (uniqueness of the relative dimension over a field for a nonempty source) gives
  `n = d + a`.
- `K → Spec k` is the base change of `q` along the unit section
  (`GroupScheme.kernel_isPullback_scheme`), so it has relative dimension `d`.
- `r = |I|`: `GroupScheme.Lie.dimension_eq_of_smoothOfRelativeDimension` identifies `r` with
  the dimension of the Lie algebra of `𝔾_m^I`, which is `|I|`
  (`GroupScheme.splitTorus.finrank_lieKernel`). Via `e'`, `T` also has relative dimension
  `r` (`smoothOfRelativeDimension_of_iso`).
- The structure morphism of `U ⊗ T` is the projection `U ×_k T → U` followed by
  `U → Spec k`. It therefore has relative dimension `r + λ`, and via `e` so does `K`.
  Uniqueness gives `d = r + λ`.

Hence `dim V_ℓ(G) ≤ |I| + 2a = r + 2a ≤ r + λ + 2a = d + 2a = n + a`.

## The equality case

If `dim V_ℓ(G) = n + a`, the chain of inequalities gives `λ = 0`. A connected smooth group of
relative dimension `0` over a field is trivial
(`GroupScheme.eq_zero_of_smoothOfRelativeDimension_zero_over_field`), so `𝟙 U = 0`. The
second projection `U ⊗ T → T` is then an isomorphism with inverse `lift 0 (𝟙 T)`. Composing
it with `e` and `e'` gives `K ≅ 𝔾_m^I`, so `K` is a split torus and hence a torus
(`GroupScheme.IsSplitTorus.isTorus`).

## Supporting module

The general Tate-module facts used above are in
[`Langlands.AbelianScheme.Tate.PrimeAdicExactness`](Tate/PrimeAdicExactness.md).

## Sources

- A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in
  Mathematics 288, 1972), registered transcription
  `grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, (2.1.8)–(2.1.11): the
  exact sequence of Tate modules and the rank count `rang T_ℓ = μ + 2α`.
- J. S. Milne, *Algebraic Groups* (Cambridge University Press, 2017),
  `milne-2017-algebraic-groups`, Lemma 15.2: prime-to-`p` powers are bijective on geometric
  points of a unipotent group.
