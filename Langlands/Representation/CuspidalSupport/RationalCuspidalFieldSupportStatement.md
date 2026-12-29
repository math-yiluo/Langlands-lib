# Cuspidality over a field of characteristic different from the residue characteristic

`Langlands.CuspidalSupport.GeneralCoefficients.RationalCuspidalSupportStatement.{u,r,v,w}`
concerns a connected reductive group scheme $G$ over a nonarchimedean
local field $F$ of either characteristic. Write $H=G(F)$ with its rational
point topology, $Z=Z(H)$ for the full group center, and $q:H\to H/Z$
for the quotient. For a coefficient field $k$ the condition is exactly
$\operatorname{char}(k)\ne p$, where $p=\operatorname{char}(\kappa_F)$.
The universes for $F$, $k$, the representation space and the finite index
type are independent, in that order.

Every open subgroup of $H$ contains a compact open subgroup $J$ with
`Compact.InvertibleProOrder k J.toSubgroup`. These are averaging levels.
The order of every finite continuous quotient of such a $J$ is a unit in $k$.

For $A$ a smooth $k$-representation of $H$, the cuspidality test is
`GeneralCoefficients.HasZeroProperJacquetCoinvariants A.representation`.
For each proper rational parabolic $P\to G$ and geometric unipotent radical
$N\to P$ it requires the ordinary `Jacquet.Coinvariants` for the image of
$N(F)\to H$ to vanish. For any maximal split torus and generic cocharacter,
this is equivalent to testing the standard radicals for all proper subsets
of the simple relative roots. Properness of the subset means that some
simple root is missing, so the test works also for an empty root system.

Under this vanishing condition the statement asserts the following.

* For **every** averaging level $J$ and $x\in A$ the set
  $$q\{g\in H:e_J(A(g)x)\ne 0\}$$
  is compact. Here $e_J$ is `Compact.normalizedAverage` for the given
  smooth action. Together with cofinality this gives the small-level
  support condition of $Z$-compactness.
* For any finite family $(x_d,\ell_d)$ in $A\times A^\vee$, where
  `SmoothDual` means the smooth part of the algebraic dual, the union
  $$\bigcup_d q\{g\in H:\ell_d(A(g)x_d)\ne 0\}$$
  is compact. A singleton index type gives each smooth matrix coefficient.
  In both assertions the projection applies to the nonzero locus. No
  scalar action of the center or descent of the function is assumed.
* If $A$ is irreducible, `fixedVectors A.representation K.toSubgroup` is
  finite-dimensional over $k$ for **every** open subgroup $K$, in particular
  for each compact open subgroup. Together with smoothness this gives
  admissibility.

For instance, on the trivial split torus all parabolic inclusions are
isomorphisms, and the trivial representation on $k$ is smooth, irreducible
and cuspidal. The characteristic condition always holds for $k=\mathbb Q$.
For $k=\mathbb C$ the standard tests, smooth coefficient supports and fixed
spaces specialize to the corresponding conclusions of
`Langlands.Aubert.General.RepresentedParabolic.RationalCuspidalSupportStatement`.

## Source and scope

Henniart and Vignéras, *Representations of a reductive p-adic group in
characteristic distinct from p*, arXiv:2010.06462v3
(`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`),
§3.3, pp. 8–10, especially Propositions 3.8 and 3.10, treats support
modulo a central subgroup, admissibility and smooth coefficients. The
cuspidality hypothesis is Definition 4.1 on p. 15. Supercuspidality in
Definition 4.5 on p. 16 concerns subquotients of induction and is not
assumed. The irreducible cuspidal conclusions are the cuspidal case of
Proposition 4.10(ii) on p. 16 and (iv) on p. 17. The standard test and
the exact compact supports, including both support conclusions without
irreducibility, are derived via `RationalCuspidalLinearSupportStatement`.
