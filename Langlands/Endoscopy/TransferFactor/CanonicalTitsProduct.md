# The product law of the pinned Tits section

`Langlands.Endoscopy.TransferFactor.CanonicalTitsProductStatement` asserts that for
any split pinning `p` of an affine group scheme over a field $K$ there exists a
function $n$ from the Weyl group of its root datum to the $K$-points of the
normalizer of its maximal torus, satisfying `IsCanonicalTitsSection p n`.

* Every Weyl element has a reduced expression, meaning a list of simple roots
  whose product of simple reflections is the element and whose length is minimal
  among such lists.
* For every reduced expression, the product in list order of the canonical
  simple lifts `p.titsNormalizerPoint` is $n$ of that Weyl element.
* For Weyl elements $u,v$, the following equality holds in the group of field points,
  with the torus product mapped in by `p.inclusion`.

$$
 n(u)n(v)=\left(\prod_{\alpha>0,\ u^{-1}\alpha<0,\ (uv)^{-1}\alpha>0}
                  \alpha^\vee(-1)\right)n(uv).
$$

The middle sign test in Lean is failure of positivity. The base of the reduced
root datum gives the dichotomy between positive and negative roots. In
characteristic two all coroot signs are the identity.

## Origin

Langlands and Shelstad, *On the definition of transfer factors* (1987), §2.1,
Lemma 2.1.A, PDF pp. 8–9 (`langlands-shelstad-1987-definition-transfer-factors`,
SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`),
give the multiplication law for representatives formed from a splitting.
This formulation uses the pinned lifts of `Langlands.GroupScheme.Rational.TitsNormalizer`
and makes word independence explicit. The generalization to arbitrary fields
is motivated by the same braid relations and rank-one squares. When multiplying
by a simple lift decreases the length, its square gives the coroot sign of the
root whose sign changes back. These are exactly the factors displayed above
when the second argument is expanded into a reduced word. This module states
the result. It does not make any assertion about alternate lifts satisfying
the normalizer test in `IsSimpleTitsElement`.
