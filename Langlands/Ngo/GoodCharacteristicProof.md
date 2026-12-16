# The order of the Weyl group in good characteristic

`Langlands.Ngo.weylOrderUnit` proves
[`WeylOrderUnitStatement`](GoodCharacteristic.md). For a reduced based root
datum with finitely many roots and finite free lattices, the Weyl group
$W$ is finite and its order is a unit in any field of characteristic zero
or characteristic $p>2h$, where $h$ is `coxeterBound b`.

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), §1.1, printed p. 8, deduces the
nondivisibility from a factorization of the Weyl group order. The argument
here derives the prime divisor bound directly from the reflection action,
root strings and the degree of a cyclotomic polynomial.

## Faithfulness and finiteness

For any character $x$, the displacement $wx-x$ belongs to the integral span
of the roots. This follows from the reflection formula and induction on
products. If $w$ fixes every root index, compatibility with the coroot
functionals shows that each one vanishes on $wx-x$. Thus the displacement
lies in the kernel of the root form, which sums the products of these
functionals. Mathlib's `RootPairing.disjoint_rootSpan_ker_rootForm` makes
the intersection with the root span zero. Hence $w$ fixes every character,
including those outside the root span, and the faithful weight action gives
$w=1$.

This proves `weylGroupToPerm_injective`. The inclusion into the finite
permutation group gives `finite_weylGroup`. With no roots this permutation
group is trivial, so the argument also covers tori with $h=0$.

## An invariant sublattice for each simple root

Fix a simple root and choose a set $S$ of simple roots of maximum cardinality
that contains it and whose sum $a$ is a root. The singleton is one choice.
The indicator function of $S$ gives the simple coefficients of $a$, so
$\operatorname{ht}(a)=|S|$ and $|S|+1\le h$.

For a simple root $j$ outside $S$, all the pairings of members of $S$ with
$j^\vee$ are nonpositive. A strictly negative pairing would give
$\langle a,j^\vee\rangle<0$. Since $a$ and $-j$ have different heights,
`RootPairing.root_add_root_mem_of_pairingIn_neg` would then make $a+j$ a
root, contradicting maximality. Thus the reflection in $j$ fixes every
member of $S$. Reflections in members of $S$ preserve its integral span by
the reflection formula. For a reduced system, invariance under the simple
reflections implies invariance under all root reflections by
`RootPairing.Base.forall_mem_support_invtSubmodule_iff`. Induction gives
$W$-invariance. This span has rank at most $|S|$, so the bound applies
individually to each simple root even for reducible systems.

## Prime divisors

Suppose a prime $p>h$ divides $|W|$. Cauchy's theorem gives an element $w$
of order $p$. Restrict it to each of the invariant sublattices above and
extend scalars to $\mathbb Q$. The resulting endomorphism $f$ has $f^p=1$
and acts in dimension less than $p-1$. Thus the irreducible polynomial
$\Phi_p$ of degree $p-1$ is coprime to the characteristic polynomial of
$f$. Evaluating a Bézout identity and using Cayley–Hamilton gives a left
inverse for $\Phi_p(f)$. The identity
$\Phi_p(f)(f-1)=f^p-1=0$ gives $f=1$. Scalar extension is injective on
endomorphisms of these finite free integral modules, so $w$ fixes each
simple root. It then fixes their span, hence every root. Faithfulness gives
$w=1$, a contradiction. This proves `prime_le_coxeterBound`.

Finally, vanishing of the order in the field would imply that its
characteristic divides the order. In characteristic zero this contradicts
positivity of $|W|$. In positive characteristic it contradicts the prime
divisor bound since $p>2h$. Thus the order is a unit.
