# The tempered character after the even derivative in a specified family

`MixedCharacterFamilyStatement` isolates the derivation of the parameter and character of $\sigma'_0$ on printed p. 132 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3. It uses Lemma 7.2.3, case (4c), together with the full derivative criterion of Theorem C.4.3 and the even case of Theorem C.4.4(2). The two derivative rules are hypotheses.

Let $d=2x+1$, $t=2y+1$, $\rho=\rho_1$ and $m=m_{\phi_0}(\rho,d)$. Use the chain of the co-tempered character $p$ and a tempered member $\sigma$ with positive block lengths and parameter $\phi_0$. On all blocks require $p$ to be the product of the correction in Lemma 7.1.2 and the tempered generator value of $\sigma$. Case (4c) imposes $m>1$ even and the opposite sign at the lower neighbor, with formal value one at length zero. The statement predicts vanishing of the derivative at full multiplicity.

`StarChain.EvenFamilyData` holds a virtual character in the lattice of irreducible classes of a local group and standard modules indexed by tempered tails $\tau$ in a specified family with parameter

$$
 \phi_2=\phi_0-m(\rho,d)+(m-2)(\rho,d-2).
$$

At $d=2$ the term of length zero is omitted. In the intended application these data represent the derivative of order $m-1$ and the modules $\Delta([-(x-1),x]_\rho)\rtimes\tau$. `EvenFamilyData.Rule` says that for the indicated multiplicity and vanishing condition, the virtual character is a single non-tempered irreducible quotient of one of these modules, with the character of its tempered tail restricted from $\sigma$. The data and rule do not themselves construct Jacquet functors or parabolic induction.

The conclusion retains such a tail and takes successive full derivatives at lengths $d+2,d+4,\ldots,t$, leaving the tail unchanged when $d=t$. It obtains a tempered $\sigma'$ with the base parameter of `StarChain.mixed`, namely

$$
 \phi_0-(m-1)(\rho,d)-(\rho,t)+(m-2)(\rho,d-2)
$$

with the same convention at zero. For each remaining block $(c,e)$ the generator value is that of $\sigma$ at $(\rho,e+2)$ if $c=\rho$, $d\le e<t$, and $e\equiv d\pmod{2}$. Otherwise it is the old value at $(c,e)$. This is `JacquetBlocks.shifted` starting at $d+2$ because its tests use the length before lowering. The duality and GL labels in `mixed` serve to specify the subsequent mixed induction data. Identifying the mixed quotient with a packet member and computing its value on the additional generator are separate steps.
