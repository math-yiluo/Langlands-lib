# Testing the residual on the unipotent part

The coefficient equations (7.3)–(7.4) in Arthur, *A stable trace formula I.
General expansions*, §7, pp. 94–95, are changes of basis in a space of
invariant distributions. On the identity part they yield a useful criterion
for the two unipotent conclusions in *A stable trace formula III*, §9,
pp. 130–131. It applies at a fixed set of places, including a purely
archimedean one.

In a part $p$, `ellipticVector` is the inverse image under the ordinary
basis coordinate map of the finitely supported invariant elliptic row.
Write $a_p$ for this distribution, $P_p$ for `properSum elliptic p`, and
$R_p=a_p-P_p$. Then `UnipotentResidual` says that in each part containing
the identity class,
$$
  a_p(f) = P_p(f)
$$
for all tests if the group is not quasi-split, and for all stably null
tests if it is quasi-split. In particular, the test space in this criterion
has no admissibility restriction. It concerns only the distributions in
one part at a time, so no infinite sum over semisimple classes is involved.

## From distribution values to coefficients

`UnipotentResidual.unipotentComparison` uses the inclusion of stable
distributions as the span of stable extended basis vectors (`StableSpan`)
only for quasi-split groups. For a non-quasi-split group the hypothesis
gives $a_p=P_p$ by extensionality and the endoscopic coordinates are those
of $P_p$. In the quasi-split case the endoscopic coordinates are always
those of $a_p$ since the distinguished term adds back $R_p$. As $R_p$
annihilates all stably null tests, it lies in the span of the stable basis
vectors. The coordinate functional for any nonstable index kills this
span, which gives the residual vanishing on the required complement.

## From coefficients to distribution values

For the reverse direction `UnipotentComparison.unipotentResidual` uses
`EllipticInputs` and the support and inclusion conclusions of
`CoefficientRecursionStatement`. In the non-quasi-split case every index
in this part is unipotent by `mem_Γunip_iff_part`. Inside the extended
elliptic range use the given comparison, and outside it both coefficients
are zero by support. Applying the inverse basis map gives equality of
distributions. For quasi-split groups expand $R_p$ on the extended basis.
Each nonzero coordinate is in the extended elliptic range, and thus in the
extended unipotent range by the choice of part. The assumed residual
vanishing forces the index into the stable subset. Evaluation at a stably
null test therefore kills each term of the finite expansion.

These implications use only the algebra of the two bases and the stated
support and span conditions. In particular they give no assertion of
independence on admissible tests at the archimedean places.
