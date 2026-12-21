# The degree of the fixed-point parametrization

`torusParameter_count` proves [`TorusParameterStatement`](TorusParameter.md).
For a finite free integral lattice $X$ and an automorphism $\theta$, write
$T=\operatorname{Hom}(X,\mathbb C^\times)$ and $d=1-\theta$. Precomposition
with $d$ gives `torusDifference`. Suppose $\ker d^2=\ker d$. Then every
class in $T/\operatorname{im}(\texttt{torusDifference})$ has exactly
$$
J=\left|\det\left(d_{\mathbb Q}\mid X_{\mathbb Q}/\ker d_{\mathbb Q}
\right)\right|
$$
representatives in $T^\theta$. Write $p$ for the map from these fixed
points to the quotient.

## Lifting a class

Factor $d=aq$ with $q$ the surjection onto $Y=dX$ and $a$ the inclusion.
The restriction $u=qa$ is injective since $d(dx)=0$ implies $dx=0$.
Fixed complex characters of $X$ are exactly those trivial on $Y$.

For any complex character $t$ of $X$, extend $ta$ along $u$ to a
character $r$ on $Y$, so $ru=ta$. Extend $r$ along $a$ to $s$ on $X$.
Both extensions exist by `Topology.exists_complex_character_extension`.
Now $sd^2=sauq=ruq=taq=td$. Hence $t/(sd)$ is trivial on $Y$ and
represents the class of $t$, proving surjectivity.

## Counting the kernel

Pullback along $X\to Y\to Y/uY$ identifies the dual of $Y/uY$ with
the kernel. Indeed, the pullback is fixed, and extending the corresponding
character of $Y$ to $X$ expresses the pullback as $sd$. Injectivity
follows from surjectivity of both arrows. Conversely, if $sd$ is fixed,
then $sa$ kills $uY$ and thus descends to $Y/uY$.

The integral index formula `Submodule.natAbs_det_equiv` applied to
$u\colon Y\to uY$ gives $|Y/uY|=|\det u|\ne 0$. The complex
dual of this finite abelian group has the same order by
`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`. Over $\mathbb Q$,
$q$ stays surjective and $a$ stays injective by flatness. Consequently
$q$ induces an isomorphism from $X_{\mathbb Q}/\ker d_{\mathbb Q}$
to $Y_{\mathbb Q}$ intertwining the induced map with $u_{\mathbb Q}$.
Conjugacy and base change for determinants give the stated
`Coefficient.quotientDet`, so $|\ker p|=|\det u|=J$.

## Summing over the fibres

Choose a section $\sigma$ of $p$. For any finite set $S$ of classes,
$(y,k)\mapsto \sigma(y)k$ gives a bijection from $S\times\ker p$ to
$p^{-1}S$. Thus $p^{-1}S$ is finite. Summing first over $k$ gives
$$
\sum_{x\in p^{-1}S} f(p(x))=J\sum_{y\in S} f(y)
$$
for every $f\colon S\to\mathbb C$.

## Relation to twisted descent

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3 (2), p. 61, reduce the map on centres to the relative
torus and count the kernel one permutation orbit at a time. For a cycle
of length $n$, the product of the coordinates parametrizes the classes
and the diagonal parametrizes the fixed points. Their map is $z\mapsto z^n$.
The image lattice argument above also works for twists satisfying
$\ker d^2=\ker d$ without permutation coordinates.

In vol. 2, VI.6.5, p. 709, the fixed parameters in (3) count each class
in (2) with this multiplicity. VI.6.2, p. 706, incorporates the factor
$j(\widetilde M)/j(\widetilde G)$ into the coefficient $i'$ of (2).
The identifications with the centres and the comparison of $J$ with
that ratio are separate from the relative torus calculation proved here.

The two volumes are `moeglin-waldspurger-2016-twisted-stabilization-1`
(SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2`
(SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
