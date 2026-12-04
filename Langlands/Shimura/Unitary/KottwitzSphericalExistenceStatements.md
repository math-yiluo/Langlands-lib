# Existence of Kottwitz's local test datum and of the right-frame Kottwitz polynomial

The declarations are in `Langlands.Shimura.KottwitzLocal`. The module states two
propositions about a second-kind involution `σ` (`SecondKindInvolution E K A`) of a
`K`-algebra `A` that is finite-dimensional over `ℚ`, where `K` is a CM field with totally
real subfield `E`, a rank `n` and a CM section `Φ` with `hΦ : IsCMSection E K Φ`. It proves
nothing. Both propositions are used in §5 of Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992), printed pp. 661–663,
to compute the trace of `Φ_v^j` on the Hecke-projected cohomology.

## Domain

Both propositions assume `0 < n`; nothing else is assumed of `A`. They concern unramified
charts `c : UnramifiedChart σ (rationalPrimePlace p) n`, which identify `K_w ⊗_K A` with
`M_n(K_w)` at every place `w` of `K` above `p` and put the transported involution in the
standard antidiagonal form. For `0 < n` the charts make `ℚ_p ⊗ A` a product of matrix
algebras `M_n(K_w)` and identify `G(ℚ_p)` with a unitary similitude group, as in Kottwitz's
setting at an unramified prime. For `n = 0` the zero algebra has charts at every prime, its
chart level is the whole group `G(ℚ_p) ≅ ℚ_p^×`, which is not compact, and no test datum
exists; the hypothesis `0 < n` excludes this case. In
`RightFrame.cmHarrisKottwitzHeckeTrace_of_inputs` (module
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction`) `n` is the rank
of a `CentralSimpleUnitaryData`, which satisfies `1 < n`.

## `SphericalBaseChangeExistenceStatement`

`SphericalBaseChangeExistenceStatement.{u, v, w, uU} σ n hΦ`: if `0 < n`, then for every
prime `p` with `K` unramified at `p` (`IsUnramifiedAt (rationalPrimePlace p) K`), every
unramified chart `c : UnramifiedChart σ (rationalPrimePlace p) n`, every ring embedding
`θ : ℂ → ℚ̄_p`, every signature function `nfun : (K →+* ℂ) → ℕ` with `nfun i + nfun (ī) = n`
for all `i`, and every `j > 0`, there are a test datum `D : TestDatum c θ nfun j` and a
spherical base change `SphericalBaseChange hΦ D`.

A test datum (module `KottwitzLocalTestDatum`) consists of a geometric chart over `ℚ̄_p`
extending `c`, an unramified extension of `ℚ_p` of degree `localDegree p θ nfun * j` with an
embedding in `ℚ̄_p` and its arithmetic Frobenius, the openness and compactness of the levels,
and a representative of the Hodge cocharacter. A spherical base change (module
`KottwitzSphericalBaseChange`) is an algebra map from the spherical Hecke algebra of the
extension to that of the chart level whose Satake transforms are related by the norm map of
cocharacters. Its function `SphericalBaseChange.fj` is the image of the cocharacter double
coset `D.phi`.

### Origin

Kottwitz (1992), printed p. 662, takes an unramified extension `E_j` of `E_v` of degree `j`
and the function `φ_j` on `G(E_j)` of *Shimura varieties and twisted orbital integrals*
(Math. Ann. 269 (1984)), the characteristic function of the double coset of the Hodge
cocharacter; "applying the base change homomorphism to `φ_j`" gives the function `f_j` in the
Hecke algebra of `G(ℚ_p)` with respect to `K_p`. The base change homomorphism is
characterized by the Satake transform (Kottwitz 1984, §2, Theorem 2.1.3 and (2.2.1), printed
pp. 293–295). The extension of degree `localDegree p θ nfun * j` over `ℚ_p` is Kottwitz's
`E_j` over `ℚ_p`: `localDegree p θ nfun` is the local degree `f_v` of the reflex field at
the place `v` defined by `θ`, and `E_v` is unramified over `ℚ_p`. The proposition
asserts that these objects exist on the Library's chart data.

## `FramePolynomialExistenceStatement`

`FramePolynomialExistenceStatement.{u, v, w, uL, uV} σ n hΦ`: if `0 < n`, then for every
prime `p`, unramified chart `c` at `p`, `θ : ℂ → ℚ̄_p`, signature function `nfun` with
`hconj`, field `L` of characteristic zero, and admissible smooth representation `π` of
`LocalPoints σ (rationalPrimePlace p)` over `L` that is spherical and irreducible over `L̄`
for the chart (`UnramifiedChart.IsSphericalIrreducible (AlgebraicClosure L) π`), and every
square root `s` of `p` in `L̄` (`SqrtPrime`), there is a polynomial `P ∈ L[X]` with
`IsKottwitzFramePolynomial θ hΦ nfun hconj c π s P`. That is, the image of `P` in `L̄[X]` is
the right-frame Kottwitz polynomial `kottwitzFramePolynomialOf θ hΦ nfun hconj s t` of a
normalized lift `t` of a principal-series parameter `ξ` of `π`
(`UnramifiedChart.HasPrincipalSeriesParameter`, `IsNormalizedLift`).

### Origin

The Satake parameter exists because the scalar extension of `π` to `L̄` is an irreducible
subquotient of an unramified principal series (Cartier, *Representations of p-adic groups: a
survey*, Proc. Sympos. Pure Math. 33, part 1 (1979), §4.3–4.4: Theorems 4.2 and 4.3, and
property (d) of the spherical principal series, by which the unique spherical Jordan–Hölder
constituent of `I(χ)` is `π_χ`).
Kottwitz (1992), §1, printed p. 657, and §5, printed p. 663, uses the characteristic
polynomial `P(π_p, E_v)` of `Φ_v` on the unramified representation `V(π_p, E_v)` of the Weil
group of `E_v`; the right-frame Kottwitz polynomial is this polynomial written through the
normalized Satake parameter, as explained in `KottwitzFramePolynomial.md`. Its coefficients
lie in the field of definition: its root power sums are the traces of the spherical
functions `f_j` with rational values on `π^{K_p}` (Kottwitz 1992, p. 662, `tr π_p(f_j) =
tr(Φ_v^j; V(π_p, E_v))`), hence lie in `L`, and a polynomial over a Galois extension of `L`
whose root power sums lie in `L` has coefficients in `L` (the coefficient-descent lemma
`RightFrame.exists_polynomial_map_eq_of_eventual_rootPowerSum_mem_range` of the module
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceInputs` is this step for
monic polynomials with nonzero constant term).

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665, registered
`kottwitz-1992-lambda-adic-simple-shimura` (PDF page = printed page − 652): §1, printed
p. 657 (`V(π_p, E_v)` and `P(π_p, E_v)`); §5, printed pp. 662–663 (`φ_j`, `f_j` and
`tr π_p(f_j) = tr(Φ_v^j; V(π_p, E_v))`).

R. E. Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. 269 (1984),
287–300, registered `kottwitz-1984-shimura-varieties-twisted-orbital-integrals`: §2,
Theorem 2.1.3 and (2.2.1), printed pp. 293–295.

P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33,
part 1, American Mathematical Society (1979), 111–155, registered
`cartier-1979-representations-padic-groups` (printed page = PDF page − 1 in the Corvallis
Part I volume): §4.3–4.4, Theorems 4.2 and 4.3 and properties (a)–(d) of the spherical
principal series, printed pp. 150–152.
