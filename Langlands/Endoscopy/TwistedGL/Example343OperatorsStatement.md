# Normalized operators in the four-dimensional example

`Example343OperatorsStatement` states the operator assertions for AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Example 3.4.3 pp. 77–78, using the quotient realization from §3.3 pp. 68–69
and the top operator from Lemma 3.4.1 pp. 69–70. The file states these
assertions without proving them.

Fix a $p$-adic field, an additive character and its self-dual measure as in
`IsNormalizedValue`. The inducing factors `Example343.trivialBlocks` are
the one-dimensional trivial smooth representations on lifted copies of
$\mathbb C$. Use these on the four singleton blocks and on the Levi of
type $(3,1)$. `Example343.OperatorConditions` is evaluated at these two
families. All exponents in this file are the actual exponents.

* `NormalizedBijection` means a bijective value of the normalized family.
  The top permutation $(23)$ exchanges the two equal exponents in
  $(1,0,0,-1)$. The statement is about the normalized operator between
  the induced representations, before further identification of the target.
* `NormalizedQuotient` asks for two normalized values and a factorization
  of their composite by a surjective intertwiner and an injective
  intertwiner through the indicated outer induction at zero. Here the
  first operator acts by $(34)$ on $(1,0,0,-1)$, giving $(1,0,-1,0)$.
  The next acts by $(13)$, giving $(-1,0,1,0)$. Their image thus realizes
  the normalized induction of the two trivial representations of ranks
  three and one.
* The dotted arrow on p. 78 moves the leading zero in $(0,-1,0,1)$ to
  the end by `Example343.w`. Its singularity means that the normalized
  family on the four parameters has no presentation regular at that point,
  expressed by the negation of `IsNormalizedHolomorphicAt`. No value at
  that point enters the factorization.

These assertions concern the arrows of the example. Commutativity with
the pinned pullback and the extension on the quotient is a separate
comparison.
