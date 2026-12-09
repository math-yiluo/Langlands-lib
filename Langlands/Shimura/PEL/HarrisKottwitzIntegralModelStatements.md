# Existence and good reduction of the integral Harris moduli schemes

## Prime-local representability

`IntegralRepresentabilityExistenceStatement` uses the arguments of
`IntegralRepresentabilityStatement`. For every sufficiently small tame level,
it asserts existence of an `IntegralRepresentation` and requires the structure
map of every such representation over \(\mathcal O_K\otimes\mathbb Z_{(p)}\)
to be separated, locally of finite type and quasi-compact.

Kottwitz defines the prime-to-\(p\) isogeny moduli problem in §5, pp. 389–391.
The map forgetting the order action leads to relative representability by
endomorphism schemes over the fine moduli of polarized abelian schemes.
Mumford–Fogarty–Kirwan construct the latter at sufficiently large full level
in Chapter 7, §3, Theorem 7.9, p. 139. Kottwitz invokes
Grothendieck–Messing deformation theory for smoothness on pp. 391–392 and
uses smoothness and finiteness of the generic connected components in his
finite type argument on p. 392. An independent quasi-compactness argument
belongs to the existence problem when one leaves smoothness to a separate
statement. Lan describes the relative Siegel construction on pp. 169–171
and uses bounded projective embeddings and Hilbert schemes to obtain
quasi-compactness on pp. 266–267. His Proposition 1.4.3.3 and
Corollary 1.4.3.6, pp. 159–162, compare integral and rational levels via
prime-to-place isogenies. [Kottwitz, *Points on some Shimura varieties over
finite fields*][Kottwitz], [Mumford–Fogarty–Kirwan, *Geometric Invariant
Theory*][GIT], [Lan, *Arithmetic compactifications of PEL-type Shimura
varieties*][Lan]

## Quantification at almost all primes

`IntegralModelAlmostAllPrimesStatement` fixes the Harris datum and the
adelic and moduli prerequisites. For each `U₀ : SmallCMLevel D` it
chooses a finite set \(S\) of rational primes before quantifying over
\(p\notin S\), `hAway`, `Dat`, and `Kp`. The hypothesis `_hsplit` identifies
the image of `inverseOpposite U₀.obj` under `finiteAdelicPointsSplit` with
the product of the pulled-back subgroup of `Kp.level` and `Kaway`. The
projection `Kaway` is compact open and defines the tame factor with the same
opposite-group convention. The hypothesis `_hOrder` identifies the
localized order as a submodule inside \(A\).

```lean
Dat.order.toSubmodule = Submodule.span (PrimeLocalIntegers p)
  (D.harrisHodgePELIntegralOrder C : Set A)
```

The conclusion bundles `IntegralRepresentabilityStatement`,
`IntegralLevelMapFiniteEtaleStatement`, and `IntegralDivisionProperStatement`.
It concerns every sufficiently small tame level and every transporter map
between such levels, with properness conditional on `D.IsDivision`.

### Comparison with the Lefschetz statement

`CMHarrisKottwitzLefschetzGeometricSideStatement` fixes \(U\) and chooses an
exceptional set for each Hecke element. At \(U₀=U\) it can enlarge that
set by the set supplied here and the finitely many primes required for
the Hecke element and its levels. At a prime under consideration the
consumer's `hsplit` has the same splitting and `Kaway` as `_hsplit`,
with the chart subgroup `c'.level` in place of `Kp.level.subgroup`.
The identification `chartLevel_eq_map_finiteLocalMap` singles out this
subgroup as the \(p\)-component of the fixed level. Once `Kp` is chosen
at that component, the equality of the two subgroups transports `hsplit`
directly. The smallness place for \(U\) stays in the tame projection after
excluding its underlying rational prime. Kottwitz uses a hyperspecial
local factor of the fixed level and the local Hecke unit outside the
exceptional set in §1(b)–(c), pp. 655–656, and the geometric trace in §5,
pp. 661–662. [Kottwitz, *On the \(\lambda\)-adic representations associated
to some simple Shimura varieties*][KottwitzInvent]

The trace statement leaves the left order and lattice available for this
choice. At its split good primes the arithmetic comparison uses the
localization of `D.harrisHodgePELIntegralOrder C` and the completion of
`D.harrisHodgePELIntegralLattice C` for `Dat`. Outside finitely many primes,
the completed order is maximal, the lattice is self-dual for the fixed
pairing, and the reflex determinant has integral coefficients. These
restrictions come from the ramification, the indices of full lattices,
the Gram determinant and the finitely many determinant coefficients.
In the split matrix coordinates the right stabilizer of the completed
global lattice is the integral compact subgroup. The restricted-product
comparison for a fixed compact open, described in
[`KottwitzGoodPrimesAdelic.md`](../Unitary/KottwitzGoodPrimesAdelic.md),
identifies that subgroup with the local factor of the fixed level outside
finitely many primes. Thus the arithmetic comparison can choose `Dat` to
meet `_hOrder` and choose `Kp` at the level required by the chart.

### Scope of spreading out

The integral-model programme uses a common model for the fixed rational
level and compares its functor with the prime-local functors at the
prescribed hyperspecial factors. Its steps A1–A3 give the relative
representability, the finite étale level covers, and the spreading and
descent used here. [The integral model, §4][IntegralModelProgramme]

The stabilizer condition on the right level alone allows different left
orders. For example, in the split pair \(M_n(\mathbb Q_p)\times M_n(\mathbb Q_p)\)
with the transpose-swap involution, take \(n\ge 2\) and
\(b=(d,d^{-t})\) for \(d=\operatorname{diag}(p,1,\ldots,1)\). Left
multiplication by \(b\) preserves the pairing and commutes with the right
action, so it carries the standard self-dual lattice to one with the same
right stabilizer and conjugates its product maximal order to a different
order. The localized order hypothesis gives the equality needed to compare
the integral left actions. With the order fixed, the integral tame functor
uses its involution and determinant condition and the rational away level.
The determinant conditions for two bases agree by invertible linear
substitution, since their polynomials agree after substitution over \(K\)
and \(\mathcal O_K\otimes\mathbb Z_{(p)}\) injects into \(K\). The completed
lattice enters the level comparison at \(p\). Lan's Remark 1.4.2.7 and
Corollary 1.4.3.7 discuss order and lattice dependence on pp. 157–158 and
162–163, with a clarification of the remark recorded in the thesis errata,
p. 11. [Lan's thesis][Lan], [thesis errata][LanErrata]

For a fixed \(U₀\), the spreading argument needs one finitely presented
model over \(\mathcal O_K[1/N]\) whose prime-local base changes represent
the moduli functors at the tame projections of \(U₀\), with the fixed
localized order. Its generic fibre is the rational Harris scheme at \(U₀\)
with the base convention of `GenericFibreComparisonStatement`. This
moduli comparison is required in addition to a generic-fibre identification.
After that comparison, smoothness of the generic fibre and its properness
in the division case give both properties over a localization of
\(\mathcal O_K[1/N]\). Removing the rational primes below the omitted closed
points gives a finite set. The finite-presentation limits are in EGA IV₃,
8.8.2, pp. 28–29, and the property limits are in IV₃, 8.10.5, pp. 37–38,
and IV₄, 17.7.8, p. 75. [EGA IV₃][EGA3], [EGA IV₄][EGA4]

Kottwitz gives division-case properness on p. 392 and the level covers
on pp. 392–393. At sufficiently small levels the objects have trivial
automorphisms, and refinements of a level orbit are parametrized by the
finite étale cover associated to the finite set of cosets of the finer
level. Translation for a conjugate level is an isomorphism and combines
with an inclusion to give a general transporter map. A common tame
refinement of the projection of \(U₀\) and any other small tame level
therefore transfers smoothness and division-case properness by composition
and descent along finite étale surjections. This accounts for the
quantification over all small tame levels after \(S\) is chosen.
[Kottwitz, §§5–6, pp. 392–393][Kottwitz]

[Kottwitz]: https://doi.org/10.1090/S0894-0347-1992-1124982-1
[KottwitzInvent]: https://doi.org/10.1007/BF02100620
[GIT]: https://link.springer.com/book/9783540569633
[Lan]: https://www.kwlan.org/articles/cpt-PEL-type-thesis.pdf
[LanErrata]: https://www.kwlan.org/articles/cpt-PEL-type-thesis-errata.pdf
[IntegralModelProgramme]: ../../../notes/harris/kottwitz-lefschetz-side-programme.md#4-the-integral-model
[EGA3]: https://www.numdam.org/item/PMIHES_1966__28__5_0.pdf
[EGA4]: https://www.numdam.org/item/10.1007/BF02732123.pdf
