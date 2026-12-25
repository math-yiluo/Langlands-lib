# Splitting the orbit and sign products

The theorem `rootParameter` proves `RootParameterStatement` of the module
`Langlands.Endoscopy.Cover.RootParameter`.

`rootParameter` first constructs Weil choices on the two parts. For an
inclusion $i$, both the stabilizer of $a$ and the stabilizer of its opposite
pair agree with the corresponding groups for $i(a)$, by equivariance and
injectivity. Use the inverse image of the representative set and retain the
transversals and the two chosen elements. If an index in the image is a
translate of a representative or its opposite, the inverse action and
negation put the representative in the image as well. This proves orbit
coverage and also the positive-index condition. Injectivity transfers
uniqueness.

`partition` splits a finite product by filtering on membership in the first
image and its complement. Each of the two inclusions gives a bijection onto
the corresponding filtered set. Apply this calculation to the Tits product
and the gauge change. The filters agree by equivariance, and the factors
agree by preservation of labels.

The same partition on representatives gives the quotient of the inner
coset products. Indeed both stabilizers and both sets of coset choices agree
at each included root, so the arguments of the Artin map and character are
unchanged. Multiplying by the gauge change quotient proves the exact
parameter identity.

For independent choices on $H$ and $Q$, apply the change-of-choice laws
from the given `ParameterFormulas` to compare each choice to the restricted
one. Changing a gauge to itself has empty sign filter and gives $1$. If the
two conjugating elements taking the arbitrary choices to the restricted ones
are $a$ and $b$, multiply the two identities. Since the dual torus is
commutative, the resulting principal cocycle is the one for $ab$.
