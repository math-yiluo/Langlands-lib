# Relative factors under change of auxiliary extension

`TransitionPairing.Comparison` isolates the common-complex argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.5 pp. 35–38, especially the comparison of the two pulled-back
dual classes on p. 37 and the calculation in the doubled group on p. 38
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
It gives sufficient data for comparing the relative factors of
[Bifactor](Bifactor.md) over a nonarchimedean local field of characteristic
zero. The data have to be supplied for the auxiliary extensions in question.

## Evaluation on the comparison torus

In the intended application $P$ is the group of simultaneous translations
and $\chi$ is the character $\lambda_{12}$. `CharacterModel` uses a maximal
torus $A$ in a group $Z$, corresponding to $\Sigma_{12}$ in the doubled
group. It takes the homomorphism from $P\times P$ on rational points and
a character $\omega$ whose pullback is $\chi\times\chi$. The Galois
complex `points` uses the geometric points of $A$. The Weil complex
`parameters` uses its geometric dual with the pointwise topology on the
cocharacter lattice and the action in [WeilDual](WeilDual.md).

The model requires a pairing and a cocycle $\zeta$ whose pairing with
rational points evaluates $\omega$ on $A$. For the projected point $a$,
`Decomposes` requires that its image in $Z(F)$ be the image of $(g,1)$
times a point of a closed subtorus killed by $\omega$. This abstracts the
anti-diagonal calculation. Multiplicativity gives
$\langle a,\zeta\rangle=\chi(g)$. The identification of the doubled
character, the pairing evaluation and the kernel condition are hypotheses.

## Comparing the two inverse pairings

Let $p,q$ be the two pairing terms. A common geometric cycle maps to both
geometric classes, allowing changes by boundaries. The common dual class
is the pullback of the second one. Multiplying this class by the image of
$\zeta$ gives the pullback of the first one. The maps in these comparisons
and in the projection to $A$ are adjoint for the supplied pairings.

Write $B_p,B_q$ for the pairing values before inversion. Naturality and
invariance under boundaries move both evaluations to the common complex.
Multiplicativity in the dual variable, followed by adjunction for the
projection and the preceding evaluation, gives
$B_p=B_q\,\chi(g)$. Thus `Comparison.delta` gives
$B_q^{-1}=\chi(g)B_p^{-1}$. In particular the multiplier on passing to
the second relative factor is $\chi(g)$.

`RootProduct.Identified` requires a bijection of root orbits and fieldwise
transport of each term, including its type, norms and auxiliary data.
Reindexing proves equality of the root products. With this identification
on both rows, `TransitionPairing.relative` concludes
$$
b'.\mathrm{relative}(y,s)=\chi(g)\,b.\mathrm{relative}(x,r).
$$
This calculation leaves the construction of the comparison maps and
cocycles, and the choice of an absolute normalization, separate.
