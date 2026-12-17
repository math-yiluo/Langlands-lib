# Open restriction preserves both middle bounds

`Langlands.Geometry.Perverse.openRestriction` proves
[`OpenRestrictionStatement`](OpenRestriction.md) for an open immersion
$j:U\hookrightarrow X$ with $X$ of finite type over a field. The proof
uses the [support and orthogonality predicates](Basic.md) directly.
It requires neither separatedness of $X$ nor a choice of truncations.

## Extension by zero

The proof of `stable` adapts the argument of `boundedConstructible_openImmersionLowerShriek_obj`
in `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible`.
For a commutative condensed coefficient ring, exactness of extension by
zero gives $H^q(j_!K)\simeq j_!H^q(K)$. The right side vanishes outside
the original bounds on $K$ and is constructible in every degree. Here
it suffices that the underlying space of $X$ is Noetherian, which follows
from finite type over a field. Specializing to the chosen $\ell$-adic
coefficients gives `openExtensionStable`.

The derived adjunction for levelwise extension by zero has invertible unit,
so its left adjoint is fully faithful. As in `fullyFaithfulBoundedConstructibleOpenImmersionLowerShriek`
in `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedComplement`,
compose with the full subcategory inclusion on $U$. This composite is
`extendByZero` followed by the inclusion on $X$. Faithfulness of the
latter inclusion lets us deduce full faithfulness of `extendByZero`.
Thus the unit of `extendPull` is invertible.

## Support and orthogonality

For `le_extendByZero`, use [`le_iff_of_cover`](ImmersionSupportProof.md)
on the open and its reduced closed complement. On the open, the unit
identifies $j^*j_!K$ with $K$. On the complement, the pullback of $j_!K$
is zero by disjointness. Every ordinary cohomology fibre there is zero,
so the support test holds on both pieces.

For restriction, [`le_pull`](ImmersionSupportProof.md) supplies the upper
bound. To prove `ge_pull_open`, take $K$ in middle degrees at least $n$
and $A$ in middle degrees at most $n-1$ on $U$. By the previous step,
$j_!A$ has middle degrees at most $n-1$. Every map $j_!A\to K$ vanishes
by orthogonality. In particular the adjoints of a map $A\to j^*K$ and
of the zero map agree. Injectivity of the adjunction bijection gives the
lower bound on $j^*K$.
