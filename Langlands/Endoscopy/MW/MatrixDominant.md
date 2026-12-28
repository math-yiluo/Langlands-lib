# Putting a matrix cocharacter in the pinned chamber

`Langlands.Endoscopy.MW.MatrixDominantStatement` gives a matrix form of
the choice of a standard pair and a compatible pinned action in Mœglin
and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.3.3, p. 60, following (1). In that construction a cocharacter in the
fixed centre defining the Levi commutes with lifts from the smaller
extension. This statement uses precisely the centralizing lifts and
applies to any matrix cocharacter satisfying that condition.

Let $F$ have characteristic zero and let $d$ be geometric Galois pinning
data for an affine group locally of finite type over $F$. Write $D$ for
the associated based datum. Suppose $q$ maps a group $W$ densely into the
absolute Galois group and `RealizesMatrixAction d q L` holds for a matrix
extension $L$. Take an algebraic matrix cocharacter $i$ whose values on
complex points belong to the kernel of $L\to W$. Assume each $w$ has some
lift in $L$ whose matrix commutes with every value of $i$.

Then one can choose a closed representation $R$ of the canonical dual
with image on complex points equal to that same kernel, and a dominant
$x\in X(D)$ fixed by the full star action, such that the composite of
the dual cocharacter of $x$ with $R$ equals $i$ as a morphism. Each $w$
still has a lift in $L$ implementing the prescribed pinned action for
$q(w)$ in this representation. The two lift conditions are pointwise
in $w$ and impose no choice of a homomorphic section.
