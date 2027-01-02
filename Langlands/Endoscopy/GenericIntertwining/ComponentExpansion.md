# Extending intertwining operators over two cosets

`ComponentExpansionStatement` concerns a group $G$ with an open subgroup $H$ of index two, presented as a group $L$ by a topological isomorphism $e:H\to L$. Both parabolics $P,Q$ in $G$ lie in $H$. The decompositions $R,S$ in $L$ correspond under $e$ to the restrictions of $P,Q$. The two Levi representation families act on the same vector space and agree under both Levi identifications. All inductions include the positive half modulus.

## Statement

Suppose $k\in K$ is outside $H$ and $G=H\sqcup Hk$. Write $K'=e(H\cap K)$. Given a family $A_z:I_R(\sigma_z)\to I_S(\sigma_z)$ of intertwining operators, there exists a family $B_z:I_P(\pi_z)\to I_Q(\pi_z)$ satisfying `Component.OnCosets`. For each $f$ and $g\in G$ the function $u(e(x))=f(xg)$ on $L$ is a section and satisfies

$$
(A_z u)(e(x))=(B_z f)(xg)\qquad(x\in H).
$$

The same $B$ works for all scalar functions $d$, sets of parameters $U$ and filters $l$. Suppose that on each input flat for $K'$, the output of $d(z)A_z$ is eventually along $l$ a finite sum of flat sections with coefficients analytic at each point of $U$. Then $d(z)B_z$ has that property on inputs flat for $K$, with its output sections flat for $K$ in the expansion. Flatness means independence of the restriction to the specified subgroup from the parameter. This formulation covers a meromorphic family after clearing denominators and a regular family near a given point. It assumes no compactness of $K$.

## Origin

This is an internal step toward the disconnected case of the normalized product in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 and §A.6. For an even orthogonal parabolic contained in the special group, the integration variables preserve each right coset. This suggests applying the special group operator separately to the two restrictions of a section. Restriction and translated extension by zero describe these operations in the compact picture, leading to the transfer of `LeviParabolic.ExpandsAlong`. The statement concerns intertwiners and their expansions. Identification of the measures and of the normalizing scalars is separate.
