# Comparing stable Levi labels on paired tests

The rearrangement of the geometric expansion in J. Arthur, *A stable trace
formula I. General expansions*, §10, pp. 139–140, uses a stable Levi
coefficient in different occurrences. This module derives a sufficient
criterion for comparing two presentations of the label in one simultaneous
coefficient system. It combines the ordinary elliptic vector of §2,
(2.6)–(2.7), the changes of basis in §5, (5.3)–(5.5), and the coefficient
recursion in §7, (7.1)–(7.4).

`StableLeviLabel.TestChange` compares the parts containing the two selected
indices. It specifies bijections of the ordinary and extended bases, the
latter preserving the selected coordinate. Each test $g$ on the right must
have a partner $f$ on the left with a scalar $k$. For those paired tests
we require the same comparison $k x(f)=y(g)$ for corresponding ordinary
basis distributions, corresponding extended basis distributions, and the
two ordinary elliptic vectors. The last condition concerns the distribution
built from the ordinary elliptic coefficients. Matching on all tests on
the right is an explicit hypothesis. The admissible expansion (2.7) alone
does not give this condition.

For either basis, `TestChange.repr_eq` transports distributions by the
linear equivalence induced by the index bijection. By linearity, evaluation
of the transported distribution on $g$ agrees with $k$ times evaluation
on $f$. Since every $g$ occurs, any two distributions satisfying this law
are identified by transport. Taking ordinary coordinates of the elliptic
vectors gives `invariant`. Taking extended coordinates of each ordinary
basis vector and restricting to the selected index gives `inverse`.

`TestChange.Auxiliaries` compares pairs of a proper representative and a
stable index. Compatibility of the two image maps in the selected parts
restricts the bijection to the fibres. Preservation of the elliptic domain
and admissibility then identifies the relevant pairs. Equality of the
rational auxiliary weights supplies the corresponding equality over $\mathbb C$.

`Related` allows either an identical label or such a comparison with
related children at every relevant pair. Equality of settings and of the
underlying selected indices suffices in the first case by uniqueness
within the system. The system supplies the lower families for `changes`,
so `Related.coeff_eq` follows by the rank induction of `StableLeviAlignment`
under `CoefficientRecursionStatement`. Constructing the test partners and
the bijections for distinct auxiliary models is a separate geometric input.
