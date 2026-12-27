# Norm kernels for the rigid lattice quotient

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math.
**184** (2016), §4.1, pp. 578–580, uses a colimit of norm kernels modulo
augmentation. This module derives properties of that construction for use
with central torus extensions. The exact sequence arguments below are
internal lemmas.

## Representatives

For an integral Galois representation $M$ split at some level, `normKernel`
is the union of $\ker N_i$ over splitting levels $i$. On refinement the norm
is multiplied by the relative index (`PairingKernel.levelNorm_of_le`). Thus
sums are handled at a common refinement and the union is a submodule.

`isNormZero_iff` applies this to $M=\pi_1(\bar G)$. The image of the union
in $M/I\pi_1(G)$ contains the generators of `YbarPlusTorRed`, hence their
span. The augmentation subgroup is killed by the norm at any splitting
level, by `PairingKernel.levelNorm_augmentation`. Thus **every** representative
of a class of this span belongs to the union. The converse follows by
taking the class itself as a generator.

## Exact sequences

If Galois permutes an integral basis, applying the coinvariant projection
to $N_i x=0$ gives $|\Gamma/N_i'|[x]=0$, where $N_i'$ is the subgroup
of the level. Torsion-freeness of permutation coinvariants gives $[x]=0$
(`mem_coinvariants_ker`).

For an equivariant short exact sequence $0\to M\xrightarrow{a}B\xrightarrow{p}P\to0$,
suppose $M$ is torsion-free and $B$ splits at some level. If $i$ splits
$M$ and $P$, it also splits $B$ (`split_middle`). Indeed, for $\sigma$ in
the subgroup of $i$ write $\sigma y-y=a(x)$. Since $\sigma$ fixes $x$,
iteration gives $\sigma^n y-y=a(nx)$. Take $n$ to be the order of the
image of $\sigma$ in the finite quotient acting on $B$. Injectivity of
$a$ and torsion-freeness force $x=0$.

Suppose also $N_i M=M^\Gamma$. For $x\in\ker N_i$ in $P$, take any lift
$y$ to $B$. Its norm is $a(w)$ by exactness. Left translation permutes the
terms of the norm (`levelNorm_fixed`), so $w$ is fixed by injectivity of
$a$. Write $w=N_i z$. Now $y-a(z)$ lifts $x$ and has zero norm. The lemma
`lift_norm_zero` returns both the splitting property and this lift.
