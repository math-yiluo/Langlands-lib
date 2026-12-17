# Descent through a lattice and the weighted count

The theorem `latticeAction` proves `LatticeActionStatement` from
`Langlands.Ngo.Counting.LatticeAction`. This is the twisted geometric
point comparison motivated by Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§8.1.9–13, pp. 138–140.

## The action on the quotient

Write $q:G\to Q$ and $\pi:X\to Y$ for the represented fppf quotients by
the lattice $L$. We first descend the morphism $(g,x)\mapsto\pi(gx)$
through $q\times\pi$. Each quotient map is a coequalizer of sheaves, hence
locally surjective. Intersecting the two covering sieves of lifts gives local
surjectivity of their product.

Suppose two pairs on a scheme test have the same image. By the orbit sieve
description of an fppf action quotient, locally we have $g=dg'$ and
$x=ex'$ for $d,e$ in the lattice. On the intersection of the two covers,
invariance under $d$, commutativity of $G$, and invariance under $e$ give
$$
\pi((dg')(ex'))=\pi(g'(ex'))=\pi(e(g'x'))=\pi(g'x').
$$
Separatedness of the represented sheaf of $Y$ gives equality on the test.
In `factor` this compatibility on scheme tests implies compatibility on
sections of every fppf sheaf. Effective epimorphism descent gives a unique
map of sheaves, which full faithfulness carries back to a morphism
$Q\times Y\to Y$.

The factorization equation is precisely `IsActionMap`. The lemma
`quotient_ext` allows us to check an equality after lifting a point of
a quotient locally. For the unit law, lift the point of $Y$. For the
multiplication law, lift the two group elements and then the point of
$Y$ on successive covers. The action laws on $X$ then give the desired
identities after projection. `schemeActionOfPointLaws` packages the result
as a scheme action. Uniqueness follows from uniqueness of the factorization.

## Simple transitivity on geometric fibres

An fppf covering sieve on $\operatorname{Spec}\bar k$ contains the identity.
Indeed, choose a nonempty member locally of finite presentation. Its source
is Jacobson and a closed point gives a section over the algebraically closed
field. Applying this to the sieves of lifts and the orbit sieves proves both
surjectivities on geometric points and transitivity of $L(\bar k)$ on each
fibre. The fibre of $q$ at the identity identifies its geometric kernel
with the image of $L(\bar k)$.

For freeness, let $g$ in this image fix $x\in X(\bar k)$. The étale scheme
$L$ has discrete underlying space. The lattice point defining $g$ therefore
factors through a closed point with finite residue field $K$ over $k$.
Write $g$ as the extension of $p\in G(K)$.

The geometric stabilizer of $x$ is quasi-compact, so its image in $G$ lies
in a single quasi-compact open $V$. Each $g^n$ fixes $x$ and hence lands in
$V$. Since $\operatorname{Spec}\bar k\to\operatorname{Spec} K$ is surjective,
each $p^n$ factors through $V$ as well. The open $V$ is of finite type over
$k$, so `finite_fieldPoints` gives finiteness of $V(K)$. Thus the powers of
$p$ form a finite set, and $p$ and $g$ have finite order. The lattice
inclusion is monic, so the lattice point has finite order too. Torsion
freeness forces $g=1$. Applying this to $g^{-1}g'$ gives uniqueness of a
kernel element carrying one lift to another.

## Twists and weights

Composition of scheme morphisms shows that both projections commute with
geometric Frobenius. Their equivariance follows from the descended action.
The theorem `freeQuotient` now gives the equivalence $E$ of twisted
groupoids, sending a point with twist $(x,p)$ to $(\pi(x),q(p))$ and an
arrow labelled $h$ to one labelled $q(h)$. Finally `IsFinite.of_equivalence`
transfers finiteness from the target, and `weightedCard_pullback` gives
equality of the weighted counts for every invariant weight on the target
over a characteristic zero field.
