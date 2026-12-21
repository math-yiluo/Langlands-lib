# Geometric lifts for the stable component group

Arthur, *A stable trace formula II. Global descent formulas*, §1 p. 14 and
§2 pp. 25, 27, uses the rational points of the component scheme in stable
descent. The local groups in the ambiguity of the Jordan decomposition
and the global group in (2.9) both require this convention. The following
construction over a field is internal to representing those components.

Let $F$ have characteristic zero, $Q$ be connected reductive, $x\in Q(F)$,
$C=Q_{x,+}$ the full centralizer and $P=C/C^\circ$ the fppf quotient. For
$q:G\to Q$, `stableLifts` is the subgroup of $P(F)\times G(\bar F)$ of
pairs $(c,g)$ with $q(g)\in C(\bar F)$ of component $c_{\bar F}$. Its
projection onto $P(F)$ is `stableLiftProjection`.

* For the quotient model of any smooth affine group, extend the model to
  $\bar F$. Surjectivity of `comparison` there gives a representative of
  each geometric component in the quotient of point groups. Lift it once
  more to a point of the group and use naturality of the identification
  with coefficient points. For a `CentralQuotient` (connected reductive
  source and target and induced central torus kernel), surjectivity on
  geometric points of $q$ now gives a pair above every $c\in P(F)$.
* The fppf quotient has kernel $C^\circ$ on all test schemes. The component
  of $q(g)$ is trivial exactly when $g$ belongs to the geometric points of
  $q^{-1}(C^\circ)$. This uses injectivity of $P(F)\to P(\bar F)$ and
  the monomorphism $C\to Q$. This kernel test needs no surjectivity of $q$.

The construction requires no surjectivity of $C(F)\to P(F)$. It concerns
geometric lifts only and makes no assertion that a given lift acts by a
rational automorphism of the descendant.
