# Projecting the ordinary formula onto the identity part

Arthur, *A stable trace formula I. General expansions*, §2, pp. 30–32,
(2.6)–(2.8), writes the contribution for a Levi as a sum over the classes
at the extra places followed by adjoint restriction. To compare this with
the stable terms of §§7–8 and §10, pp. 138–141, one needs the sum as a
linear operation on the enlarged distribution. This module gives that
operation for the projection to the identity part, with the original set
called `A.V` and the enlarged set `S`.

## Product coordinates

`Y.productCoordinates q` extends the ordinary coordinates of a vector at
`q` by zero on the other parts and restricts them along the injection
$(\mu,k)\mapsto\mu\times k$. Both steps preserve finite support.
`Y.contract q r b` takes the linear combination of $r(k)b(\mu)$ with these
coefficients. Its range can be any complex vector space. `contract_apply`
uses the finite support on pairs to sum first over $k$.

`IdentityProducts` is a geometric hypothesis on the indexing of elliptic
products. If the old part of an elliptic product is unipotent modulo the
specified torus, the enlarged part must be unipotent modulo that torus.
This is the compatibility expected from a rational semisimple part whose
image in the quotient is the identity already at an original place.
It is separate from injectivity of product indexing. For the elliptic
vector at a unipotent part, `contract_ellipticVector` assumes this property,
`EllipticInputs` for the enlarged coefficients, and $b(\mu)=0$ off the
old unipotent part. Uniqueness of the unipotent part puts every contributing
product in `q`. A nonzero coefficient forces the class $k$ to belong to
`ellipticClasses` by the single-index product rule. This gives exactly the
row of `CoefficientCase.Enlargement`.

## The block

`projectΓ` gives the old basis vector on a specified part and zero elsewhere.
The full-group term uses this projection and the ordinary unit integral.
Each proper term uses induction projected to the same part and the weighted
integral. `X.IdentityParts p` specifies the enlarged unipotent parts and
product hypotheses, and requires that an induced distribution contributing
to this old identity part comes from the unipotent part of the Levi.
`block_eq_contract` proves the resulting expression for `X.block W p`.

`ellipticVector_eq_block` uses the fixed-level coordinate assertion of
`InvariantGenerationStatement`, with the restriction laws, finiteness on
this part, and elliptic inputs. It assumes the unipotent ordinary formula
with **elliptic** coefficient on the left at the old places. Comparing each
basis coordinate proves the equality of vectors. Neither this unipotent
specialization of the ordinary trace formula nor transfer at the extra
places is proved here. No inference from eventual validity at large `S`
to validity at a given `S` is used.
