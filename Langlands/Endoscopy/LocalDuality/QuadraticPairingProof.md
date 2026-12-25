# The norm character of a quadratic norm-one torus

`Langlands.Endoscopy.LocalDuality.quadraticPairing` proves
[`QuadraticPairingStatement`](QuadraticPairing.md). Let $E/F$ be a quadratic
extension of a nonarchimedean local field of characteristic zero, $K$ a
separable closure of $F$, $\Gamma=\operatorname{Gal}(K/F)$ and $T$ the
norm-one torus `WeilGm.normOneCommGroupScheme`. Write
$N=N_{E/F}(E^\times)\subseteq F^\times$ and $s$ for the fixed dual point
[`quadraticKappa`](QuadraticKappa.md) attached to an embedding
$\tau\colon E\to K$. In T. Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂* (`singapore-endoscopy-beyond-2024`, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`),
Example 3.4, p. 61 (PDF p. 74), identifies $H^1(F,T)$ with
$F^\times/N$; Example 3.14, p. 65 (PDF p. 78), takes $s=-1$; Remark 3.27
and (3.5.1), pp. 69–70 (PDF pp. 82–83), give the Tate–Nakayama pairing;
and Example 3.37, p. 74 (PDF p. 87), uses the nontrivial character
$\kappa_{E/F}$ of $F^\times/N$. The proof combines the norm boundary,
local torus duality, the order of the norm quotient and the description
of the two fixed dual points.

## Results used

* `normBoundary` ([`NormBoundaryProof`](NormBoundaryProof.md)) gives a
  multiplicative equivalence $e\colon F^\times/N\simeq H^1(F,T)$ whose graph
  is `IsNormBoundary`.
* `torusDuality` ([`TorusDualityProof`](TorusDualityProof.md)) applied to
  $T$, a torus by `WeilGm.normOne_isTorus_of_finite_separable`, gives an
  isomorphism
  $d\colon\pi_0(\widehat T^\Gamma)\simeq\operatorname{Hom}(H^1(F,T),\mathbf C^\times)$
  with `IsTorusDuality`: for every fixed point $\kappa$, class $c$ and unit
  $v$, $d([\kappa])(c)=v$ holds exactly when `HasTorusValue F K T κ c v`.
* `normResidueSign F E` ([`QuadraticNormIndex`](../../ClassFieldTheory/Local/QuadraticNormIndex.md))
  is a homomorphism $F^\times\to\{\pm1\}$ equal to $1$ on $N$ and $-1$
  off $N$, and `normSign_eq_normResidueSign`
  ([`QuadraticNormBall`](../../ClassFieldTheory/Local/QuadraticNormBall.md))
  identifies its complex value with `normSign E`. These need
  `Algebra.IsQuadraticExtension F E`, built from $[E:F]=2$, and
  `IsGalois F E`, found by instance search in characteristic zero.
  `index_range_norm_eq_two` gives $[F^\times:N]=2$.
* `quadraticKappa_cases`: every fixed dual point is $1$ or $s$.

## The norm character

The homomorphism `normResidueSign`, followed by the inclusion of
$\{\pm1\}$ in $\mathbf C^\times$, is trivial on $N$ (`normResidueSign_norm`)
and descends to a character $\bar\eta$ of $F^\times/N$. Put
$\chi_0=\bar\eta\circ e^{-1}$. If `IsNormBoundary F E K t c`, then
$e(tN)=c$, so $\chi_0(c)=\bar\eta(tN)$ is `normSign E t`. Every class $c$
is $e(tN)$ for some $t$, hence a norm boundary. Therefore a character
$\chi$ satisfies `IsNormCharacter` if and only if $\chi=\chi_0$: the
predicate prescribes $\chi(c)$ at a boundary representative of every $c$,
and $\chi_0$ has the prescribed values. This proves existence and
uniqueness of the norm character.

Since $N$ has index two, it is not all of $F^\times$. For $t\notin N$ and
$c=e(tN)$, the value $\chi_0(c)$ is `normSign E t` $=-1$, so
$\chi_0\neq1$.

## Identification with the point −1

As $d$ and the projection to components are surjective,
$\chi_0=d([\kappa])$ for some fixed point $\kappa$. By
`quadraticKappa_cases`, $\kappa=1$ or $\kappa=s$. In the first case
$\chi_0=d([1])=1$, which was excluded. Hence $\chi_0=d([s])$.

By `IsTorusDuality`, a character $\chi$ satisfies
$\chi(c)=v\Leftrightarrow$ `HasTorusValue F K T κ c v` for all $c,v$ exactly
when $\chi=d([\kappa])$: taking $v=d([\kappa])(c)$ gives one direction,
and the duality law itself the other. For $\kappa=s$ the condition is
therefore equivalent to $\chi=\chi_0$, that is, to `IsNormCharacter`.
This is the second equivalence of the statement.

## The integral chart

Let $L$ be the inverse of `quadraticCoordinate F E K h₂ τ`, as a
$\mathbf Z$-linear equivalence $\mathbf Z\simeq X_*(T_K)$. By
`quadraticKappa_apply`, $s(L\nu)=(-1)^{\nu}$, which is
`zpowersHom ℂˣ (-1)` at $\nu$. Conversely, a fixed point $\xi$ with
$\xi(L\nu)=(-1)^\nu$ for all $\nu$ agrees with $s$ on every cocharacter,
because $L$ is surjective, so $\xi=s$. Thus the witness in
[`IsKappaCharacter`](KappaCharacter.md) for the parameter
$\nu\mapsto(-1)^\nu$ is necessarily $s$, and the predicate reduces to the
graph condition at $s$. The second equivalence then gives the first. The
argument is the same for either embedding $\tau$, and it does not use
`KappaCharacterStatement`.
