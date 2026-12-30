# Conjugators of stably conjugate Levi points

Let $m:L\to G$ be a Levi embedding of connected reductive components over
a field $k$ of characteristic zero, and let $x\in L(k)$. Suppose $m(x)$
is strongly regular in $G$, so it is semisimple and its full centralizer
is a torus. `LeviRegularConjugacyStatement` asserts the following.

1. The full point centralizer of $m(x)$ is contained in the image of $m$
   as a subgroup functor, on all test schemes.
2. If $x$ and $y$ are conjugate in $L(\bar k)$, every $g\in G(k)$
   satisfying $g m(x)g^{-1}=m(y)$ lifts to a unique $l\in L(k)$ with
   $m(l)=g$ and $lxl^{-1}=y$.

This is a consequence of the characterization of Levi subgroups as
centralizers of split tori in `leviCentralizerCharacterization`, the
commutativity of a torus and faithfully flat descent. It isolates the
conjugacy argument for distinguishing images of ordinary classes inside
one stable class in the induction problem of Arthur, *A stable trace
formula I. General expansions*, §1, pp. 16–22, (1.6)–(1.7). The extra
assumption in the second part concerns geometric conjugacy **in the
Levi**. Ambient conjugacy alone may relate different geometric Levi
classes.
