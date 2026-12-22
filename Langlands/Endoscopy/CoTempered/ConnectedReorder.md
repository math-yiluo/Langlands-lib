# Transferring the standard integrals for the two reorderings

In the proof of AGIKMS, Theorem 6.5.1, Steps 1 and 2, the two
vertical arrows labelled by the reordering element use the original
and translated inducing representations. `ConnectedReorder.matched`
constructs `MatchedReorder` for this pair from the convergence and
squared modulus identity for one standard integral on an open normal
subgroup of finite index. This is an internal reduction for using an
integral theorem on connected rational points when the full group can
have additional components.

The source parabolic and the pullback of the target by the lift have
common Levi $M$. Each radical lies in the open subgroup $K$, and the
two parabolics come with semidirect decompositions on intersection with
$K$. The Levi on $K$ is $M\cap K$. The hypotheses include the full
radical and intersection Haar data and compatibility with the quotient
measure, preservation of the quotient measure under the natural
identification, unimodular radical moduli, closedness of $M$, the
translated representation, a Levi equivalence and a nonzero scalar.

* `section_at` restricts a section after right translation by an
  arbitrary $x$ in the full group. The two projections agree on the
  intersection, and the Levi half-character is unchanged because the
  entire source radical is inside $K$.
* `full` takes the weak integral of the restricted translate at the
  identity. The quotient homeomorphism takes the class of $v$ to the
  same class in the full group. The two integrands therefore agree,
  with common section value at $vx$. Each smooth functional for $M$
  stays smooth by continuous pullback to $M\cap K$, so the representing
  vector works for every required test at $x$. This argument only
  needs openness and the stated radical and measure comparisons.
* `squared` expresses the squared modulus identity using the ambient
  Haar characters of the two radicals and their intersection. These
  three characters agree with their restrictions on $M\cap K$. For
  $m\in M$, raise $m$ to the index of $K$ and use injectivity of this
  positive integral power on nonnegative real numbers.
* `matched` applies `MatchedReorder.ofFull` on the full group. The
  Levi equivalence supplies convergence for the second integral with
  the same quotient measure.

This construction does not prove the input convergence theorem on $K$
or identify the two resulting operators with particular packet arrows.
