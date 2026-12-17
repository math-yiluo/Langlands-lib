# Geometric monodromy of pointed discrete étale torsors

`Langlands.Ngo.EtaleRightTorsor.monodromy` proves `MonodromyStatement` of
[`Langlands.Ngo.Endoscopy.Monodromy`](Monodromy.md). Let $X$ be connected and
locally noetherian, let $x$ be a geometric point over an algebraically closed
field, and let $D$ be a discrete group. The group may be infinite and its
universe is independent of that of $X$.

The convention for a right torsor with frame $p$ uses a section $s$ on a
finite étale scheme $Y$ and a lift $y$ of $x$ with
$$
  s(y)=p,\qquad s(\gamma y)=p\rho(\gamma).
$$
The theorem assembles four results in the order of the statement.

1. [`Monodromy.realize`](MonodromyRealization.md) starts from a locally
   constant homomorphism $\rho:\pi_1(X,x)\to D$. Its finite image gives a
   finite étale scheme with labelled geometric fibre. Relative labels define
   a transition function, and the associated right torsor has the displayed
   monodromy at its tautological frame.
2. [`Monodromy.unique`](MonodromyFiber.md) compares two witnesses on their
   fibre product. Equality of the sections at the chosen lift persists under
   transport, so the two homomorphisms agree.
3. [`Monodromy.comparison`](MonodromyComparison.md) gives a unique pointed
   equivariant map along $\varphi:D\to E$ if the two pointed torsors have
   monodromies $\rho$ and $\varphi\circ\rho$. On a connected common cover
   the transition functions agree after applying $\varphi$, allowing the
   map to descend.
4. [`Monodromy.normal`](MonodromyNormal.md) assumes in addition that all
   stalks of $X$ are integrally closed domains. Finite sets of transition
   values on irreducible étale charts define a finite locally constant
   subsheaf of frames. Its representing scheme supplies a finite étale
   witness. Consequently the geometric fibre has a frame, and every frame
   has monodromy by right translation.
