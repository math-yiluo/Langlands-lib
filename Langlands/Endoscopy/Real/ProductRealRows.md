# Canonical real parameters for the product construction

`realRow c k` constructs a real Weil class of the required degree for each
kind `c` and natural weight `k`. The formula for the matrices in
`ProductGlobalization.Model` makes sense for all such weights. The extra
conditions of `Kind.Weight` specify which weights may occur in a discrete
prescription.

For a line, `RealLine.sign` takes the value $1$ on the complex subgroup
and $\varepsilon$ on its other coset. Multiplicativity follows by checking
the two possible signs and the parity of each factor. The map is continuous
because parity is continuous with discrete target. `RealLine.parameter`
uses the degree-one diagonal representation. Its elements are semisimple
and its Deligne part is constant.

For both kinds of plane `RealPlane.angular` is the continuous character
$z\mapsto(z/|z|)^k$. Multiplicativity follows from that of the norm,
and continuity follows from the nonvanishing of $z$ and its norm.
Since $z\bar z=|z|^2$, conjugation in the domain inverts the character.
At $-1$ the value is $(-1)^k$. Substituting in the induced representation
of `ProductRealPlane` gives the two matrices required by `Model`.

`realRows` applies this construction to each index of the shape, and
`realSum` forms the corresponding unordered sum with trivial Arthur
factor. `model_iff` and `weightModel_iff` use uniqueness from
`ProductRealModel` to characterize the two predicates by equality to
these explicit classes. This does not establish membership in a marked
endoscopic image.

For an orthogonal index `CM.Realized.realRow_eq` identifies the row with
the induction of the complex local component of a realized CM character.
Indeed `CM.twice_exponents` computes the angular weight as the initial
one above the distinguished place and as the scaled one elsewhere.
The identification then follows from `CM.Realized.model_iff`.
