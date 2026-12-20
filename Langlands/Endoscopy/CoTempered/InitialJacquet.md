# Almost supercuspidality and positive derivatives

`InitialJacquetStatement` gives the multiplicity bound and full derivative vanishing used in Lemma 7.2.2(1) of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 122–123 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The statement is conditional on the derivative and Jacquet identifications below. It isolates the part of Corollary C.4.5 on p. 176 needed for the block calculation.

## Jacquet modules

Use [Definition 7.2.1](AlmostSupercuspidal.md) with the supplied parabolic system $C$ on the group of $\pi_0$. In `JacquetTwistOccurs Y C π₀ m s` some maximal proper parabolic has Levi coordinates $\mathrm{GL}_m(E)\times H$ and the normalized Jacquet module of $\pi_0$ has an irreducible subquotient
$$
(\rho\otimes |\det|_E^s)\boxtimes\tau
$$
with $\rho$ irreducible unitary supercuspidal. Here $Y$ supplies the topology and normalized absolute value on the local field $E$. The formula uses the actual quotient of a subrepresentation from `ClassicalLevi.Occurs`. The rank is positive by the definition of the Levi data.

In applications $C$ must use the parabolics of the group itself. For the full even orthogonal group this includes the convention on pp. 165–166 of adjoining the normalizer of the based pair to the connected parabolic and its Levi when stable, and retaining the connected parabolic and Levi otherwise. The match with this choice is part of the input.

## Derivative inputs

Write $v=[q_0]$ for the class of the tempered representation $\sigma=\widehat{\pi_0}$ and $[p_0]$ for the class of $\pi_0$ in a common free commutative monoid of finite multiplicities. `InitialJacquetInputs` requires an injective linear map $A$ carrying $v$ to $[p_0]$. In the intended application this is unsigned Aubert duality. For each present block $(c,d)$ of `S.param σ` with $d\ge 2$ put $k=m(c,d)$ and $x=(d-1)/2$. Write $D,D'$ for the two first derivative maps at these indices. The following are explicit hypotheses.

* $A(Dv)=D'(Av)$ is the specialization of Lemma C.2.3, pp. 168–169, for a derivative at $\rho|\det|_E^x$ and the derivative at its conjugate contragredient.
* `S.deriv c d σ = none` exactly when $D^k v=0$. This matches the full derivative convention of [NeighborSign](NeighborSign.md). Definition C.2.1, pp. 167–168, divides the iterate by $k!$, which does not change vanishing.
* If $k\ge 2$ and $D^k v=0$, then $D^{k-1}v\ne 0$. Both parity cases of Theorem C.4.4, pp. 175–176, have this consequence.
* If $D'[p_0]\ne 0$, there is a `JacquetTwistOccurs` witness of rank `dim c` and exponent $-x$. This retains the consequence of Definition C.2.1 needed for unitarity. Conjugate contragredience preserves the unitary supercuspidal factor and reverses the exponent. Only existence of a unitary supercuspidal of that rank is required.

The identifications of the labels, maps and parabolics with a specific packet are external to this implication. Given these inputs and `IsAlmostSupercuspidal C π₀`, the conclusion for every such block is $k\le 1$ and `S.deriv c d σ = none`. Length one is unrestricted.
