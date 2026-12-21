# Unramified group orders in the comparison of covering measures

`Langlands.Stabilization.Descent.CoveringUnramifiedCountStatement` states the cohomological count and its consequence (2) in the proof of Lemma VII.4.2(ii) of Mœglin–Waldspurger (MW). This module states the result and does not prove it.

## Unramified cohomology

Write $\Gamma=\widehat{\mathbb Z}$ for the unramified Galois group in Frobenius coordinates. The Lean type `Langlands.Weil.ProfiniteIntegers` is the profinite completion of the integer group written multiplicatively. Either Frobenius convention gives the same count.

The coefficient group $\Xi$ is finite abelian with a $\Gamma$-action by automorphisms. Local constancy of every orbit map expresses continuity for the discrete topology on $\Xi$. `unramifiedFixed Ξ` is the subgroup $\Xi^\Gamma$. `Langlands.Endoscopy.StableOrbit.LocallyConstantH1` consists of cohomology classes having a locally constant representative. The group law comes from `Langlands.Endoscopy.LocalDuality.AbelianH1`. In these conventions a cocycle satisfies

$$
z(\sigma\tau)=z(\sigma)\,\sigma(z(\tau)),
$$

and the change by $a\in\Xi$ takes $z(\sigma)$ to $a^{-1}z(\sigma)\sigma(a)$. Such changes preserve local constancy under the stated action hypothesis. The first two conclusions are finiteness of this cohomology group and the equality on p. 798

$$
|\Xi^\Gamma|=|H^1(\Gamma,\Xi)|.
$$

## The finite groups in (2)

For finite groups $Y,Z$, the last conclusion is $|Y|=|Z|$ given an exact sequence

$$
1\longrightarrow\Xi^\Gamma\xrightarrow{i}Y\xrightarrow{q}Z
\xrightarrow{\delta}H^1(\Gamma,\Xi)\longrightarrow 1.
$$

The hypotheses are injectivity of $i$, equality of each intermediate image with the following kernel, and surjectivity of $\delta$. The middle groups need not be abelian. In MW, at a place $v$ outside $V$, $Y=K_{1,v}(\mathbb F_v)\times K_{2,v}(\mathbb F_v)$ and $Z=K_v(\mathbb F_v)$ are the groups of points of the reductive quotients. The central covering has kernel $\Xi$ of order prime to the residue characteristic. The centrality gives a homomorphism for the connecting map, and MW use Lang's theorem for the exact sequence. The statement takes this sequence as input for the count and does not assert its construction.

These orders occur with counting measure in the Tamagawa normalization of VII.4.1(2). The comparison also requires the identity of Lie lattice volumes in VII.4.2(1) and compatibility of the $L$-factors. The count here concerns only the finite group factors.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.4.1(2), p. 796, and VII.4.2, pp. 796–798, especially the exact sequence, the equality of orders and (2) on p. 798. `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
