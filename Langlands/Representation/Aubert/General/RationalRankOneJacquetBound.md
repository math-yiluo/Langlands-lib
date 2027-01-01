# Total length of maximal Jacquet modules of a maximal induction

`RationalPointFamily.RationalRankOneJacquetBoundStatement` states an
inequality on actual rational points of a connected reductive group over
a nonarchimedean local field. Fix a maximal split torus and a generic
cocharacter. Write $S$ for the simple roots and take a subset $K$ with
$|K|+1=|S|$. The source $Y$ belongs to `rationalFiniteRank` of rank $|K|$
on the standard Levi scheme, with its induced torus and cocharacter. This
is the full rank of that Levi by `faceLeviRootEquiv`.

Pull $Y$ back to the literal Levi subgroup along the inverse of
`leviRationalPointHomeomorph` and let $X$ be its normalized standard
induction to the ambient group. For the normalized standard Jacquet
functors $p_J$, the asserted bound in extended natural numbers is

$$ \sum_{J\subseteq S,\ |J|=|K|}\ell(p_J X)\le 2\ell(Y). $$

Here $\ell$ is `repLength` on the underlying representations. The sum
keeps every index even when different indices label associated Levi
subgroups. There is no irreducibility or semisimplicity hypothesis on $Y$.

## Origin

This is the finite-length, intrinsic Levi version of the bound
`rationalMaximalCuspidalJacquetBudget` in
`Langlands.Representation.Aubert.General.RationalMaximalCuspidalJacquetBudgetProof`.
That bound uses irreducible cuspidal sources on literal Levi subgroups and
indexes targets by the omitted root. Exactness of normalized induction and
Jacquet functors and additivity of length motivate the factor $\ell(Y)$.
The role of this estimate in a two-layer calculation is to exclude extra
constituents once the kernel and quotient contributions have been detected.
The statement alone does not specify those maps or split the Jacquet module.
