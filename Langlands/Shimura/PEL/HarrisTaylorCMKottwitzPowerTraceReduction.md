# Kottwitz's power-trace identity from the case of nonzero fixed vectors

> **Historical CM chart.** The comparison in `CMHarrisKottwitzFixedVectorPowerTraceStatement` needs both the inverse-opposite frame action and the change of CM base. For the normalized tower at `vθ`, use the right-frame polynomial indexed by `θ.comp (starRingEnd ℂ)`. The earlier frame-only correction leaves the place to be transported. The conditional reductions retain their stated hypotheses. See [CM place and frame conventions](../../../notes/harris/cm-frame-frobenius-conventions.md).

> **Superseded.** `CMHarrisKottwitzFixedVectorPowerTraceStatement` takes the ordinary Kottwitz polynomial `IsKottwitzPolynomial` at the chart places. The ordinary action on the Harris cohomology tower uses `g ↦ op(g⁻¹)` on right frame transporters, and for this action Kottwitz's polynomial is `IsKottwitzFramePolynomial` ([KottwitzFramePolynomial](../Unitary/KottwitzFramePolynomial.md)). The earlier frame-only revision pointed to the right-frame form of this proposition, which takes `IsKottwitzFramePolynomial` at the chart places; this file does not contain it. This statement is kept as published, is not proved, and is not a step of the route to Harris's Theorem 1.2; `cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace` below relates old-frame statements. The notice does not concern the lemmas of the sections on tensor products, the local map, spherical support and representations without fixed vectors, which involve no Kottwitz polynomial.

The declarations are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. This module
states the proposition `CMHarrisKottwitzFixedVectorPowerTraceStatement` and proves the
theorem `cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace`. The theorem derives
`CMHarrisKottwitzPowerTraceIdentityStatement` (module
`HarrisTaylorCMKottwitzTraceIdentityInputs`) from that proposition. The new proposition
is the published one restricted to representations `π_f` with a nonzero vector fixed by
the level of `U`, and without its two clauses about sphericity. The module does not prove
`CMHarrisKottwitzFixedVectorPowerTraceStatement`, so it does not prove
`CMHarrisKottwitzPowerTraceIdentityStatement` outright.

The parameter telescope (the data `D`, `C`, the geometric premises from `preservation` to
`htor`, the representability `q`, the coefficient field `K`, the representation `ρ`,
`existence`, `geometry`, `hRigid` and the small level `U`) and the derived-category
universes `wS` and `wR` are those of `HarrisTaylorCMKottwitzTraceIdentityInputs`,
verbatim.

Two parts of the published proposition are proved here without any trace formula:

- if `π_f` has no nonzero `U`-fixed vector, `a = 0` and `S = ∅` satisfy every clause;
- if `π_f` has a nonzero `U`-fixed vector, then at every prime `p₀` of the chart clauses
  the component `π_{p₀}` is spherical. This is the second statement of Kottwitz's §6, and
  its proof here uses no purity.

## Tensor products and extension of scalars

Let `G` act on `V_p` through a homomorphism `φ : G → G_p` and a representation `ρ_p` of
`G_p`, and on `V_a` by `ρ_a`; `G` acts on `V_p ⊗ V_a` by `Representation.tprod`.

- `fixedVectors_ne_bot_of_tprod`: let `H ≤ G` and `K_p ≤ G_p`, and suppose that every
  `x ∈ K_p` is `φ g` for some `g ∈ H` acting trivially on `V_a`. If `V_p ⊗ V_a` has a
  nonzero `H`-fixed vector, then `V_p` has a nonzero `K_p`-fixed vector. In a basis `b`
  of `V_a`, the coordinate maps `x ⊗ y ↦ b^*_i(y) x` (the private `rightCoordinate`)
  commute with `ρ_p(x) ⊗ 1`. So the coordinates of an `H`-fixed vector are
  `K_p`-fixed, and a vector with vanishing coordinates is zero.
- `isIrreducible_baseChange_of_tprod`: if the extension of scalars to a field `Ω` of the
  representation of `G` on `V_p ⊗ V_a` is irreducible, so is that of `ρ_p`. A
  subrepresentation `W` of `Ω ⊗ V_p` gives the subrepresentation
  `Φ(W) = ⨆_y (r_y)_Ω(W)` of `Ω ⊗ (V_p ⊗ V_a)`, where `r_y(x) = x ⊗ y`; it is stable
  because `(ρ_p(φ g) ⊗ ρ_a(g)) ∘ r_y = r_{ρ_a(g) y} ∘ ρ_p(φ g)`. `Φ(⊥) = ⊥` and
  `Φ(⊤) = ⊤`, so `ρ_p` is nontrivial. For a basis vector `b_{i₀}` of `V_a`, the
  coordinate `c = rightCoordinate b i₀` retracts `r_{b_{i₀}}`, and `c_Ω(Φ(W)) ≤ W`. Hence
  `Φ(W) = ⊥` forces `W = ⊥` and `Φ(W) = ⊤` forces `W = ⊤`.
- `fixedVectors_baseChange_eq_bot`: if `ρ` has no nonzero `H`-fixed vector, neither has
  its extension of scalars to a field `Ω`. In a basis of `Ω` over `K`
  (`TensorProduct.equivFinsuppOfBasisLeft`), the coefficients of an `H`-fixed vector of
  `Ω ⊗ V` are `H`-fixed vectors of `V`.

## The local map at a prime

`dividingLocalMap_rationalPrimePlace_bijective`: for an algebra involution `σ` of a finite
`ℚ`-algebra and a prime `p`, the local map `σ.dividingLocalMap p` from the points over
the product of the completions at the places dividing `p` to the points at
`rationalPrimePlace p` is bijective. Every finite place of `ℚ` containing `p` is
`rationalPrimePlace p` (`eq_rationalPrimePlace`), so evaluation at it is an algebra
isomorphism, and `AlgebraInvolution.pointsEquiv` carries it to the points.

## Spherical support without purity

`isSphericalIrreducible_of_fixedVectors_ne_bot` has these hypotheses:

- `π_f` is irreducible over `K̄` and has a nonzero vector fixed by the level of `U`;
- at a prime `p₀`, `F` is unramified (`KottwitzUnramified.IsUnramifiedAt`);
- the image of the level of `U` under `finiteAdelicPointsSplit p₀` is
  `K_{p₀} × K^{p₀}`, where `K_{p₀}` is the preimage of the level of an unramified chart
  `c` under the local map;
- `π_f ≅ π_{p₀} ⊗ π^{p₀}` as in the published proposition.

It concludes `c.IsSphericalIrreducible K̄ π_{p₀}`: unramifiedness of `F` is the
hypothesis. Irreducibility of `π_{p₀}` over `K̄` comes from that of `π_f`, through the
isomorphism (`KottwitzUnramified.scalarExtensionEquiv`,
`KottwitzUnramified.isIrreducible_of_repEquiv`) and `isIrreducible_baseChange_of_tprod`.
For a nonzero vector of `π_{p₀}` fixed by `c.level`, transport the `U`-fixed vector along
the isomorphism (`fixedVectors_ne_bot_iff_of_equiv`) and apply
`fixedVectors_ne_bot_of_tprod`. Its hypothesis holds because each `x ∈ c.level` is the
image `dividingLocalMap(y)` of some `y` (by the bijectivity above), and `(y, 1)` lies in
`K_{p₀} × K^{p₀}`. It is therefore the image of some `g` in the level of `U`. That `g`
maps to `x` at `p₀` (`AlgebraInvolution.dividingLocalMap_finiteAdelicPointsSplit`) and
acts trivially on `π^{p₀}`, whose action factors through the prime-to-`p₀` component.

This is the second statement of Kottwitz's §6 (printed p. 664): if `a(π_f) ≠ 0`, then
`π_p` is unramified. Kottwitz deduces it from `a(π_f) ≠ 0 ⇔ W^i(π_f) ≠ 0` for some `i`
(Theorem 1(a), p. 657), whose proof uses purity. Here it follows from the nonzero
fixed vectors and the hyperspecial level, which Kottwitz's setting supplies. His
`W^i(π_f) = Hom(π_f^K, H^i)` is formed with `π_f^K`. His Hecke test function `f`
(p. 655) acts by `0` on the irreducible constituents of the cohomology other than those
isomorphic to `π_f^K`, acts on `π_f^K` by a nonzero scalar, and is normalized by
`tr π_f^K(f) = 1`. §4 takes `K` with `π_f^K ≠ 0` (p. 660), and at the good primes his
level is `K^p K_p` with `K_p` hyperspecial (condition (b), p. 656).

## Representations without fixed vectors at the level

`subsingleton_cmHarrisHeckeMultiplicity_of_fixedVectors_eq_bot`: if `π_f` has no
nonzero `U`-fixed vector, the Hecke multiplicity space `cmHarrisLambdaTowerHeckeMultiplicity`
is a subsingleton in every degree. Its source is the space of `U`-fixed vectors of
`π_f ⊗ K_λ`, which is zero by `fixedVectors_baseChange_eq_bot`.

`cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot`: under the same hypothesis,
`CMHarrisKottwitzAtPlaceTrace` holds at every place `v` with `a = 0` and every `P`. The
witnesses are the embedding `K_λ → ℂ` given by `coefficientCompletionEmbedding` and
`padicAlgClComplexEquiv`, the zero space in every degree with its identity
automorphism, and `N = 0`. Both sides of the trace identity vanish. The isomorphism with
the Hecke multiplicity space is `LinearEquiv.ofSubsingleton`, and it intertwines any two
maps.

## The proposition for nonzero fixed vectors

`CMHarrisKottwitzFixedVectorPowerTraceStatement` has the binders of
`CMHarrisKottwitzPowerTraceIdentityStatement`: division, reflex, irreducibility of `ρ`
over `K̄`, `π_f`, admissibility and irreducibility over `K̄`. It adds one hypothesis,
`fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥`: `π_f` has a nonzero vector fixed
by the level of `U`. It asks for one integer `a` and one finite set `S` of primes such
that:

- (auxiliary places) the auxiliary clause of the published proposition holds verbatim:
  for every `ℓ`, both derived-category instance families, every `λ` above `ℓ` and every
  finite set `T` of finite places of `ℚ`, there are a place `p ∉ T` with `ℓ ≠ p`, a
  place `v` of `F` above `p` and a monic `P` of positive degree with `P(0) ≠ 0`
  satisfying `CMHarrisKottwitzAtPlaceTrace` at `v` with `a`;
- (chart places) at every prime `p₀ ∉ S` satisfying the published chart hypotheses (`F`
  unramified at `p₀`, an unramified chart `c` whose level is the `p₀`-component of `U`,
  and `π_f ≅ π_{p₀} ⊗ π^{p₀}`), for every `θ`, `√p₀` and `P` with
  `IsKottwitzPolynomial` (the ordinary polynomial at `v = vθ`; see the notice above) and every coefficient
  place `ℓ ≠ p₀`, the identity `CMHarrisKottwitzAtPlaceTrace` holds at `vθ` with `a`
  and `P`. This clause is verbatim the published one.

The proposition asks only for an integer `a` that works for every place, coefficient
place and derived-category instance at once. In the source, this role is played by the
signed coefficient `a(π_f)` of (5.5), defined on printed p. 657. The proposition is
Kottwitz's (5.5) (p. 663) for `π_f` with `π_f^K ≠ 0`, at the places of the unramified
charts, without the weight statement, with the ordinary polynomial `IsKottwitzPolynomial`
in place of Kottwitz's polynomial for the action of the tower (see the notice above). The published clauses "`a ≠ 0` implies `π_{p₀}` spherical" and "if
`π_{p₀}` is not spherical the identity holds with `P = 1`" are left out, because the
reduction proves them.

## The reduction

`cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace` proves
`CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR}` from
`CMHarrisKottwitzFixedVectorPowerTraceStatement.{wS, wR}`, by cases on whether `π_f` has a
nonzero `U`-fixed vector.

- No such vector: take `a = 0` and `S = ∅`. For the auxiliary clause, the finite places of
  `ℚ` are infinite (`Rat.HeightOneSpectrum.primesEquiv`), so some `p` lies outside
  `T ∪ {ℓ}`; `v` is any place of `F` above `p` (`finitePlacesAbove_nonempty`) and
  `P = X − 1`. Every identity comes from
  `cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot`, and the sphericity clause is
  vacuous because `a = 0`.
- Such a vector exists: `a`, `S`, the auxiliary clause and the Kottwitz-polynomial clause
  come from the hypothesis. At each prime of the chart clauses,
  `isSphericalIrreducible_of_fixedVectors_ne_bot` makes `π_{p₀}` spherical. This proves
  the sphericity clause, and the non-spherical clause holds vacuously.

The choice `a = 0` in the first case is consistent with Kottwitz. His `W^i(π_f)` is
`Hom(π_f^K, H^i)`, which vanishes when `π_f^K = 0`. Two of his constructions assume
`π_f^K ≠ 0`: the Hecke test function `f` acting on `π_f^K` by a scalar with
`tr π_f^K(f) = 1` (p. 655), and Lemma 4.2 on `a(π_f)` (p. 660).

## What the proposition requires

Kottwitz's proof of (5.5) for `π_f` with `π_f^K ≠ 0` uses:

- the Lefschetz–Kottwitz point count (5.1) (printed pp. 661–662). It uses the smooth
  projective model at `v` and the formula for `tr(f × Φ_v^j; H)` of *Points on some
  Shimura varieties over finite fields* (§§16–19). That formula reduces to (5.1)
  because `ℜ(I₀/ℚ)` vanishes for the centralizer `I₀` of every `γ₀ ∈ G(ℚ)`. This is
  §2, Lemma 2 (p. 658), and it is invoked on p. 661. In *Points*, (19.5) (p. 442) is the
  count on the whole moduli scheme, with the factor `|ker¹(ℚ, G)|`; that scheme is the
  disjoint union of `|ker¹(ℚ, G)|` copies of the canonical model for `(G, h⁻¹)` (§8).
  (19.6) is the count on a single copy;
- the base-change function `f_j` with `tr π_p(f_j) = tr(Φ_v^j; V(π_p, E_v))` for
  unramified `π_p` (p. 662), Lemma 3.1 (p. 659) and the base-change fundamental lemma of
  Clozel and Labesse, giving (5.2) (p. 663);
- Lemma 4.1 and the trace formula (4.1) (p. 660), giving (5.3) (p. 663);
- pseudo-coefficients at infinity, the definition of `a(π_f)` and Lemma 4.2 (p. 660),
  giving (5.4)–(5.5) (p. 663);
- the normalization identifying Kottwitz's `P(π_p, E_v)` (pp. 656–657) with
  `IsKottwitzPolynomial` (for the action of the tower, Kottwitz's polynomial is
  `IsKottwitzFramePolynomial`; see the notice above).

For the auxiliary clause, (5.5) holds at every place above all but finitely many primes,
so the auxiliary place can be taken outside any finite set `T`.

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665, registered
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`: §1, printed
pp. 655–657 (`W^i(π_f) = Hom(π_f^K, H^i)`, the normalization `tr π_f^K(f) = 1`, the
conditions (a)–(c) on the good primes, `P(π_p, E_v)`, the definition of `a(π_f)` and
Theorem 1); §2, p. 658 (Lemma 2, the vanishing of `ℜ(I₀/ℚ)`); §3, p. 659 (Lemma 3.1);
§4, p. 660 ((4.1), Lemmas 4.1 and 4.2, with `π_f^K ≠ 0`); §5, pp. 661–663
((5.1)–(5.5)); §6, p. 664 (the second paragraph).

R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), 373–444, registered `kottwitz-1992-points-shimura-finite-fields`,
SHA-256 `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`: §8 (the
moduli scheme as `|ker¹(ℚ, G)|` copies of the canonical model) and §§16–19, with
(19.5)–(19.6) on p. 442 (the point count used for (5.1)).

The proposition transcribes Kottwitz's (5.5) onto the Library's objects, for `π_f` with
nonzero fixed vectors at the level, with the ordinary polynomial at the chart places. The lemmas and the reduction are internal derivations
and add no mathematical claim beyond them.
