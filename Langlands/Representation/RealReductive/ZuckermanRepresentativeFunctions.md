# Representative functions for relative cohomology

The module `Langlands.Representation.RealReductive.ZuckermanRepresentativeFunctions`
provides a coefficient model for the two translations used in Wallach,
*Real Reductive Groups I* (1988), §6.2, pp. 175–180. The model uses the Library's
`RealReductiveGroup.compactPair` and its algebraic modules with continuous
coefficients and specified tangent derivatives.

For a complex vector space $V$, `Zuckerman.functions R V` is the subspace of
functions on the maximal compact subgroup $K$ of the form
$$ f(k)=p(E(k)x). $$
Here $E$ is a finite-dimensional compact pair module in the universe of the
ambient algebra, $x$ belongs to its space and $p$ is a linear map to $V$.
The product of two modules realizes a sum of coefficients. The adjoint action
on the full complex Lie algebra gives `adjointModule`, which also supplies a
presentation of zero. No topology or dimension assumption on $V$ is needed.

The right action sends $f(k)$ to $f(kg)$. It is locally finite since the orbit
of one coefficient lies in the image of the finite-dimensional space of $E$
under `coeff E p`. The two Lie actions are
$$
 (L_X f)(k)=-p(dE(X)E(k)x),\qquad (R_X f)(k)=p(E(k)dE(X)x).
$$
For each of the argument changes $k\mapsto g^{-1}k$ and $k\mapsto kg$, the
proof first characterizes the corresponding formula by derivatives along curves
through the identity, tested pointwise against linear functionals on $V$.
Uniqueness uses separation by the algebraic dual and the spanning property
`RealReductiveGroup.mem_of_forall_isPairTangent`. This proves independence
of the coefficient presentation and linearity in $f$. Computing commutators
on coefficients then gives the Lie identities.

`rightModule` bundles the right actions. Continuity of coefficients and the
derivative and covariance laws follow from those of $E$. The left differential
commutes with both right actions, and covariance on $E$ gives the pointwise
identity $(L_{\operatorname{Ad}(k)X}f)(k)=-(R_X f)(k)$.
