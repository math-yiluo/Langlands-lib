# Choosing the value of an intertwining family at zero

`CompactSpecializationStatement` separates two steps in the use of
unitarity in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Theorem 6.5.1,
Step 4, pp. 116–117. It is a derived result about compact charts and
the specialization criterion of `UnitaryGerm`. In particular the value
of the input family at zero need not be its continued value.

Let \(A,B\) be two series of normalized induced representations of
the same group with a common compact open subgroup \(K\). Let \(R(s)\)
be a family of intertwining maps. Assume `Series.ClearedValues`, so
one nontrivial entire denominator clears all compact point evaluations
off its zero set. `Series.inChart` is the family

\[
 R_c(s)=B(s,0)\,R(s)\,A(0,s)
\]

on the two spaces of sections at zero, using the chart maps that
preserve restriction to \(K\).

* If another such family \(N\) with its own common denominator agrees
  with \(R\) on a nonempty open set, they agree as operators throughout
  a punctured neighborhood of zero. This neighborhood works for all
  sections. This comparison uses no isometry or value condition.
* Suppose the two inducing representations are exponential lines
  (`MaximalReflection.IsLine`), both inductions at zero are admissible,
  and \(P,Q\) are positive definite Hermitian inner products on the
  spaces at zero. For each section \(f\) assume that arbitrarily close
  to zero there are nonzero \(s\) with
  \(Q(R_c(s)f,R_c(s)f)=P(f,f)\). Then there exists a family \(T\) of
  intertwining maps agreeing with \(R\) at every nonzero parameter.
  It satisfies `ClearedValues` and `CompactValue`, and every algebraic
  coefficient in the two charts is analytic at zero (`Charts.Holomorphic`).

The second part uses the finite-dimensional spaces of fixed vectors
to apply the removal of poles for isometries and to pass the group
action through the limit. It supplies a value for a family given by
its punctured behavior. Identifying the inner products, establishing
the isometry test and proving the chamber integral formulas are separate
from this result.
