# Character comparison on an open normal subgroup

`IsSubgroupManifoldTraceFunction` expresses the integrated trace identity for an
action on a subgroup using the restrictions of ambient smooth compactly supported
tests. The identity requires integrability of the product with the character
function and a trace-class operator representing the integrated action.

Let \(H\) be an open normal subgroup of finite index in a finite-dimensional Lie
group \(G\). Give \(H\) the pullback of a bi-invariant Haar measure on \(G\).
Suppose an irreducible unitary representation of \(G\) restricts to a subaction
on a nonzero closed \(H\)-invariant subspace. Given trace functions \(\Theta\) for
the ambient action and \(\Phi\) for the subaction, assume they are continuous on
an open conjugation-invariant subset of \(G\) and its pullback to \(H\),
respectively. Then `exists_sum_conjugates_eq_smul_of_manifoldTrace` gives a
constant \(c\) with \(\operatorname{Re}(c)\ge 1\) such that, for every choice of
representatives \(r_q\) of \(G/H\), the identity
\[
  \sum_{q\in G/H}\Phi(r_q^{-1}h r_q)=c\,\Theta(h)
\]
holds at each \(h\) of that open subset belonging to \(H\).

The proof applies `exists_integral_sum_conjugates_eq_smul_trace` to tests
supported inside the intersection of \(H\) and the given open set. Conjugation
preserves the pulled-back measure, so the individual terms of the finite sum
are integrable after multiplication by the restricted test. The integrated
identity implies almost-everywhere equality on the intersection by uniqueness
against smooth compactly supported tests. Continuity and positivity of Haar
measure on nonempty open sets give equality at each point there.
