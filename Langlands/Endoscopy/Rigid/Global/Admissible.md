# Admissible levels of the global rigid band

T. Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
defines full sets and $\mathbb N_S$ on p. 10 and gives Conditions 3.3.1 on
pp. 25–26. See p. 29 for the tower in (3.8)–(3.9).

For an [index](Characters.md) $i$ let $E$ be the fixed field of its open
normal subgroup, $N$ its order parameter, and $S$ its finite set of places.
We use the finite group $\Gamma=\operatorname{Gal}(E/F)$ in quotient
coordinates. Given embeddings of algebraic closures at the places of $F$,
write $D_v$ for the image of the decomposition homomorphism in $\Gamma$.
`Index.Above` uses the transitive $\Gamma$-set $\Gamma/D_v$ as coordinates
for the places above $v$. Indeed, translating the chosen lift by $g$ depends
only on the coset $gD_v$. In these coordinates `liftPlace` is the identity
coset and `stabilizer_liftPlace` computes its stabilizer as $D_v$.

`Index.Admissible` requires the finite part of $S$ to be saturated under
contraction of prime ideals to $\mathbb Z$, and every finite prime containing
$N$ to belong to $S$. With all infinite places included, these express
fullness and $N\in\mathbb N_S$. The remaining conjuncts are as follows.

1. All infinite places belong to $S$ and $E/F$ is unramified away from its
   finite part, using [`IsUnramifiedOutside`](../../../Galois/RestrictedRamification/Unramified.md).
2. Each class of the ring of integers of $E$ is represented by a nonzero
   integral ideal all of whose prime divisors lie above $S$.
3. Every stabilizer of a coset above any $v$ occurs as the same subgroup
   at some coset above $S$.
4. Every element of $\Gamma$ belongs to some $D_v$ for $v\in S$.
   `coversElements_iff` identifies this with fixing a **chosen** lift.

`Index.Admissible.enlarge` keeps the field, order and embeddings fixed.
For a larger set with full finite part, the original witnesses still work.
Unramifiedness outside the set and support above it are monotone.

`Tower.Admissible` imposes these conditions at each stage of an exhaustive
[tower](Band.md). Each stage uses the same embeddings restricted to its
finite field, so that the chosen lifts agree under restriction. The order
parameters run along the same cofinal sequence as the fields and sets of
places. The comparison `Tower.restrict` applies to this sequence.
