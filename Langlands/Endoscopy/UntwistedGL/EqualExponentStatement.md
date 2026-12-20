# The untwisted identity for equal exponents

`EqualExponentStatement` concerns a positive rank over a p-adic field
$E$ (called `F` in the code). Take irreducible tempered blocks $\pi_i$
on a standard Levi and twist by $|\det|^{s_i}$. Suppose the permutation
$w$ preserves $s$ and the isomorphism classes including ranks, and
$s_i=s_j$ for every inversion $(i,j)$ of $w$. A common complex shift
satisfies both parameter conditions. In particular the positive exponent
pieces of §6.5 can use a common real shift. Repetitions may be nonadjacent.

`LeviNormalized` takes block equivalences `e` from the permuted family
$\pi'$ back to $\pi$. The tensor map, preceded by `tensorReindex` and
the equality transport `blockTensorCast`, fixes a nonzero Whittaker
functional of the inducing tensor at zero. Determinant twists are
trivial on each upper unipotent group, so this is also the normalization
for the shifted inducing data. Here each block is itself the essentially
tempered standard module. The condition makes no reference to an
operator on the induced representation.

`BlockIdentity` asserts existence and uniqueness of `IsNormalizedTo`
with target $I(\pi',s)$ and, for every such value $R$, the map equality
$I(e)\circ R=1$ on $I(\pi,s)$. `IsNormalizedTo` uses equality transport
of `IsNormalizedValue`. In this GL realization the integral uses the Tits
representative and the product of the self-dual measures for the fixed
additive character of $E$. The normalizing factor multiplies the ratios
$L(z)/[\epsilon(z)L(1+z)]$ for $\pi_i\times\pi_j^\vee$ at
$z=s_i-s_j$ over the inversions. These are the reciprocals of the
modified gamma factors in the GL pair convention. Specialization uses
a regular presentation of the normalized family even where individual
factors have poles.

`EqualExponentReductionStatement` separates three inputs. They are
existence of Jacquet families, the coefficient comparison on a chamber
and invariance in the compact model under shifts equal on inversions.
Only the reduction has those hypotheses. This file states both results.

## Source and scope

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 pp. 24–26, Theorem 1.8.1(1) p. 27, Theorem 3.5.1 p. 78 and
§6.5 pp. 113–114. Theorem 3.5.1 is phrased for Arthur parameters.
The shifted version here is derived from the tempered identity by
keeping the compact restriction fixed. It is the L-normalized use of
that theorem in §6.5. No Arthur quotient is involved in this version.
