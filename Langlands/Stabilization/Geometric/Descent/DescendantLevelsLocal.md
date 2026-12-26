# Arthur's (1.5) at one place

`LocalDescendantLevelsStatement` is the local form, at one nonarchimedean
place, of the hyperspeciality and factorization conclusions of
`DescendantLevelsStatement`. It follows James Arthur, *A stable trace formula
II. Global descent formulas*, §1, pp. 12–13, (1.5) and the paragraph that
follows (`arthur-stable-trace-formula-II`, SHA-256
`1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`), and
Robert Kottwitz, *Stable trace formula: elliptic singular terms*,
Proposition 7.1 and Corollary 7.3, pp. 385–387
(`kottwitz-1986-elliptic-singular-terms`, SHA-256
`149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`). This
file states the local theorem and does not prove it. It proves that the local
theorem, together with `LocalWeylIntegralityStatement`, implies
`DescendantLevelsStatement`.

## The local statement

Let $k$ be a field of characteristic zero, $L$ a nonarchimedean local field
over $k$, and $q:G\to Q$ a quotient of connected reductive $k$-groups by a
central induced torus. Let $M$ be an integral model of $G_L$ with reductive
group and $K=M(\mathcal O_L)$ its coefficient integral points. Let
$x\in Q(k)$ be semisimple with image $x_L\in Q(L)$, and put
$H=q^{-1}(C_Q(x)^\circ)$ (`descendant`) with inclusion $j$ (`descendantι`).
Assume that the lowest nonzero coefficient of the generalized Weyl polynomial
of $x$ (`weylDiscriminant`) has valuation $1$ in $L$. If $g\in G(L)$
satisfies $q(g)x_Lq(g)^{-1}\in q(K)$, then

1. there is an integral model $N$ of $H_L$ with reductive group whose
   coefficient integral points are
   $\{u\in H(L)\mid g\,j(u)\,g^{-1}\in K\}$;
2. every $g'\in G(L)$ with $q(g')x_Lq(g')^{-1}\in q(K)$ has the form
   $g'=c\,g\,j(a)$ with $c\in K$ and $a\in H(L)$.

Kottwitz works with an unramified group over a $p$-adic field and the
hyperspecial maximal compact subgroup $K$ of a hyperspecial point. For a
semisimple $\gamma\in K$ such that $1-\alpha(\gamma)$ is $0$ or a unit for
every root $\alpha$, Proposition 7.1 shows that the connected centralizer $I$
of $\gamma$ is unramified and that $I(L)\cap K$ is a hyperspecial maximal
compact subgroup of $I(L)$. The proof of Corollary 7.3 shows that
$\{h\in G(L)\mid h^{-1}\gamma h\in K\}=I(L)K$. Here $L$ has characteristic
zero, being a field extension of $k$.

Part 2 comes from this equality. Write $q(g)x_Lq(g)^{-1}=q(\gamma)$ with
$\gamma\in K$, so that $y=g^{-1}\gamma g$ lifts $x_L$. For a second conjugator
$g'$, the element $g'yg'^{-1}=h^{-1}\gamma h$, with $h=gg'^{-1}$, lies in $K$
up to a central factor. That factor is bounded and central, hence lies in $K$.
So $h\in I(L)K$, and $g'=h^{-1}g$ has the form $c\,g\,(g^{-1}ig)$ with
$c\in K$ and $i\in I(L)$; the element $g^{-1}ig$ lies in the connected
centralizer of $y$, which is contained in $H$. The quotient $q$ is handled
by an unramified $z$-extension, as in the proof of Proposition 7.1, and by the
equality $q^{-1}(C_Q(q(y))^\circ)=C_G(y)^\circ$ for a semisimple lift $y$.

The unit hypothesis is the root condition of Proposition 7.1. Given
integrality (`LocalWeylIntegralityStatement`), the eigenvalues of
$\operatorname{Ad}(x)$ are units, and the lowest nonzero coefficient of the
Weyl polynomial is, up to sign, the product of the nonzero differences
$1-\alpha(x)$, each integral. Such a product has valuation $1$ exactly when
every factor does. Semisimplicity is needed because Proposition 7.1 concerns
semisimple elements: for a unipotent element the centralizer need not be
reductive.

## The reduction

`descendantLevelsStatement_of_local` derives `DescendantLevelsStatement` from
`LocalWeylIntegralityStatement` and `LocalDescendantLevelsStatement`. The
completions `FiniteCompletion F v` at finite places carry the local field
structure of the local instances `completionValuativeRel` and
`completionLocalField` (module `Langlands.Stabilization.Geometric.Descent.Hyperspecial`).

- `localSection_inr` identifies the component at a finite place $v$ of the
  rational section `localSection x` with the image of $x$ in
  $Q(F_v)$. With `atPlace_map`, the condition `CarriesOutside` at $v\notin S$
  becomes the local conjugation hypothesis.
- `admissible_singleton_iff` splits admissibility into: every infinite place
  lies in $S$, and integrality outside $S$ implies the unit condition outside
  $S$.
- Integrality outside $S$: at $v\notin S$ the hyperspecial subgroup $K_v$ is
  the integral points of a reductive model, and
  `LocalWeylIntegralityStatement` gives integrality in the canonical valuation
  ring of the completion. `valuation_le_one_of_mem` turns this into
  $|a|_v\le 1$, using `FiniteCompletion.mem_canonicalIntegers_iff` and
  `diagonalPolynomial_integral_iff` for a constant polynomial.
- The unit condition outside $S$ then follows from admissibility, and
  `valuation_algebraMap_eq_one` transports it to the canonical valuation of
  the completion.
- Hyperspeciality of the levels and `FactorsAt` at finite places
  $v\notin S$ are the two parts of `LocalDescendantLevelsStatement`. At
  infinite places `FactorsAt` is vacuous, since they lie in $S$.
