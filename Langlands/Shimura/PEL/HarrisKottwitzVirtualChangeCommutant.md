# Commutant coordinates for a virtual change

Let $D$ be the central simple unitary datum with algebra $A$ over $K$, and assume $A$ is a division algebra. For a rational similitude $\gamma$, put $M=K[\gamma]$, with $\gamma$ read as its underlying unit. `VirtualChange.conjugation` is the rational algebra endomorphism $c$ of $M$ induced by the involution of $A$. Commutativity of $M$ makes the reversal of products immaterial.

`HarrisKottwitzVirtualChangeCommutantStatement` assumes regularity of $\gamma$. For any field $F$ over $\mathbb Q$ and virtual changes $b,b'$ satisfying `VirtualChange.Equivalent` over $F$, it asserts the existence of $a\in F^\times$ and $z\in(F\otimes_{\mathbb Q}M)^\times$ such that
$$1\otimes b'= a\cdot ((1\otimes b)(1\otimes c)(z)z).$$
Here $b,b'$ denote the underlying elements of $M$.

This implication converts the commuting unit in the definition of local equivalence into a field tensor unit. It derives from the regular division centralizer calculation `exists_sum_pow_of_commute_regular_division` and flat scalar extension of the element centralizer by `baseChangeElementCentralizer`. It makes the norm equation available for the real sign test and for transporting local realizations.
