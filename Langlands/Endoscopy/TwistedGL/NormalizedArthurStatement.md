# The normalized twisted operator on the GL quotient

`NormalizedArthurStatement` states the comparison in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Theorem 1.9.1 (p. 28), for positive rank over a $p$-adic field in the
ordered string model of §3.3 (pp. 66–69). The representation on which
one compares the operators is the induction of the actual row images.
The extension is specified by descent from the standard module as in
§1.4 (pp. 18–19).

## Input

Take `Strings` and a discrete series for each summand. Use the pinned
involution `glTwist` with continuous field involution $c$, a $c$-invariant
unitary additive character $\psi$ and its self-dual measure $\nu$. Write
$\delta$ for the tempered blocks at the successive distinct weights of
each row, and $v$ for these weights. The outer permutation $\sigma$ goes
from the reversed Levi to the original one. As at the start of §3.4
(p. 69), assume a twisted match on the inducing representation. Precisely,
there is a family of irreducible unitarizable row quotients $J_0$ for
which `HasTwistedLeviMatch` holds. This asks for equality of the block
shapes and an isomorphism of the external tensor representations after
twist and permutation. It imposes no condition on an intertwining
operator on the ambient group.

## Statement

The assertion recovers `Strings.Matches`, supplies regular row families
and the unique reordering value, and identifies the refined permutation
$\rho$ and the second-order Weyl element. For every such family and value
write $J$ for the images, $q$ for the row projections and $d$ for
`langlandsProjection`. The map $d$ is a standard projection from the
induction $I$ in decreasing weight order to the induction $Y$ of $J$ at
zero. Matched data $\delta',J',q'$ exist. For every such choice there are
two conclusions.

* There are maps $e$ on the finer blocks with `IsCommonNormalization`
  and `ArthurDiagram`. These maps are normalized in both orders. The
  diagram of Theorem 3.4.2 includes the identity $dU=Vd$ on sections
  for the twisted operators corresponding to $e$ and its row descent.
* There are outer block maps $b:J'\to J$ with `IsNormalizedLeviQuotient`.
  This condition uses the standard module of the outer Levi, as on p. 28.
  It can be tested independently of $e$. For **every** such $b$,
  `AgreesWithArthur` asserts existence of a Whittaker twist on $I$ and
  existence and uniqueness of the normalized twisted value $V$ on $Y$
  formed with $b$. For every Whittaker twist $T$ on $I$, this $V$ is an
  involutive twisted intertwiner satisfying

  $$ V(r x)=r(T x) \qquad (r\in\operatorname{Hom}_{G}(I,Y)). $$

  In particular one can take $r=d$. For every $A$ satisfying
  `IsArthurDescent` for $T$, the conclusion gives $V=A$.

The two conclusions distinguish the common choice used in the diagram
(pp. 70–73) from the normalization in the formulation of Theorem 1.9.1.
No tempered comparison or analytic continuation statement is a hypothesis
here. The statement concerns operators in the specified representation
models. It does not construct the strings from an abstract parameter.
