# Standard operators in stages on a translated torus

`ShiftedStageIntertwiningStatement` is a conditional comparison of the
standard pairs in [full weight blocks](BlockRegularity.md). It addresses
a difficulty with applying [comparison in stages](StageIntertwining.md)
at a singular parameter. Even a dense open set of regular composite twists
can miss the entire translate of the outer torus through the inner twist
\(\nu\). The hypothesis [ProjectedDenominatorStatement](ProjectedDenominator.md)
provides a way to choose new fractions using compactness of the fibers of
the projected height.

Use nested rational charts with descent geometry \(G\), full height lattices,
an admissible character on the ambient space and a normalized inner model.
Let \(p\) be the homomorphism of tori dual to height projection.
Take two full weight blocks \(W,V\) at the same level, with regular sets
\(S,S'\), and a base block isomorphism \(i\) given by evaluation of the inner
section on the common compact picture. Neither \(0\in S\) nor \(\nu\in S'\)
is required.

For each outer chamber \(T\), the conclusion chooses an extension \(U\), a
linear equivalence \(j\) of their fixed spaces, nonzero constants \(c,c'\)
and composite operator fractions \(J,J'\) in the two directions. Each
denominator is nonzero on an open dense subset of the outer torus under
\(s\mapsto t+p(s)\) for every \(t\). The same choices satisfy two identities.

* For any composite parameter \(t\) and displacement \(h\), evaluation at
  \(z=t+G.A.\mathrm{shift}(h)\) recovers the two given operators of \(V\)
  whenever \(z\in S'\) and both new denominators are nonzero there.
* For an outer parameter \(s\) and displacement \(\ell\), put
  \(z=\nu+p(s)+G.A.\mathrm{shift}(\operatorname{extendParam}(\ell))\).
  When \(s+C.\mathrm{shift}(\ell)\in S\) and both new denominators are
  nonzero at \(z\), the two evaluations are invertible and satisfy
  \[
    j W.J(s,T,\ell)=c J(z)i,\qquad
    i W.\mathrm{opp}(s,T,\ell)=c' J'(z)j.
  \]
  This assertion also applies outside \(S'\).

The statement concerns the two fractions at points of definition. Passage
to singular values of the chamber weight is a separate question.
