# Geometric coefficients and the extended elliptic sets

James Arthur, *A stable trace formula I. General expansions*, §7,
pp. 92–95, defines the orbital and elliptic coefficients by (7.1)–(7.4).
`CoefficientFamilies` gives one step of both recursions. The two values
of `GeometricRange` distinguish the orbital problem at $V$ and the elliptic
problem at a sufficiently large set usually called $S$.

## Inputs

Fix a distribution basis $D$. One supplies the proper transfers, the
invariant coefficients in each semisimple part, the stable coefficients
on the smaller auxiliary groups, and the set `lowerEll` of pairs
$(G',\delta')$ with $\delta'$ in the stable elliptic set of the auxiliary
group. The indexing of `ProperTransfers` enforces the smaller-group
condition, including the quasi-split inner form at equal derived dimension.
The auxiliary coefficients are taken on the stable restriction only.
`EllipticInputs` states the support conditions on the invariant and lower
elliptic inputs, using zero extension from the admissible indices.

Within each part $p$ there are finitely many nonzero invariant inputs and
finitely many nonzero lower inputs mapping into $p$. The latter condition
counts preimages separately. Neither condition bounds the total number of
parts. Constructing these inputs from the invariant expansion and smaller
cases, and justifying finiteness for them, are separate from the operation
defined here.

## Construction

For either range, let $a_p$ be the invariant coefficient vector. In the
space of test functionals $U_p$, `properSum` forms
$$
 R_p=\sum_{(G',\delta')\mapsto\delta\ \text{in }p}
 \iota(G,G')\,b^{\widetilde G'}(\delta') B_p(\delta).
$$
The scalar weight is the rational input interpreted in $\mathbb C$.
Under the matching law, $B_p(\delta)$ is the pullback of the auxiliary
stable distribution. Irrelevant pairs give zero and do not enter the sum.

`residualCoordinates` takes the coordinates of $A_p a_p-R_p$ in the
entire basis $B_p$, where $A_p a_p$ denotes reconstruction. For quasi-split
$G$ this yields `b` or `bEll`. `stable` restricts these coordinates to
$\Delta$ for use at the next step. In `endoscopicCoordinates` the
distribution is $R_p$ plus the reconstruction of the residual coordinates
when $G$ is quasi-split, and just $R_p$ otherwise. Its $A_p$ coordinates
give `aEnd` and `aEndEll`. The elliptic coordinate functions are defined
on all indices for the linear algebra. Only their values at admissible
indices are used as Arthur's elliptic coefficients.

## Elliptic domains

`ΔEell` is the union of the supports of the inverse rows from
$\Gamma_{\rm ell}$ and the relevant images of `lowerEll`. Intersecting
with $\Delta$ gives `Δell`. The union of the supports of the forward
rows from `ΔEell` gives `ΓEell`. The definitions use the elliptic sets
even where coefficients vanish.

`EllipticComparison` is the pointwise assertion of Global Theorem 1 on
these domains. It includes equality of the two invariant-basis coefficients
on admissible `ΓEell`, and for quasi-split $G$ vanishing of `bEll` on
admissible `ΔEell` outside `Δell`. It is a separate proposition.
