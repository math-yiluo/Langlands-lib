# Naturality on restriction of a paired Levi operator

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §1.10 p. 30, defines the combined operator by a diagram on the full
Levi and a twisted character identity. Remark D.2.2 p. 182 uses tests on the
identity component and still sums over full inducing classes. The following
criterion isolates the compatibility needed when several restrictions have
common summands. It is derived from the two formulas and twisted character
independence, with an explicit extra condition on the full distribution.

Let \(M\) be locally profinite with Haar measure \(\mu\). Let \(H\) be a
subgroup and \(\chi\) a locally constant character taking value \(1\) on \(H\)
and \(-1\) elsewhere. This includes \(H=M\). Suppose \(\theta\) is a
continuous automorphism of finite order preserving \(\chi\). Take a finite
family of pairwise inequivalent irreducible admissible \(\pi_b\), closed
under this twist via a permutation \(\delta\) and isomorphisms
\(\pi_b\simeq\chi\otimes\pi_{\delta b}\). Let \(A_b\) be isomorphisms
intertwining \(\pi_b\) with \(\pi_b\circ\theta\).

`LeviNaturalityStatement` assumes
\[
  T(f)=T(\chi f),\qquad
  T(f)=\sum_b\operatorname{tr}(\pi_b(f)A_b)
\]
for all Schwartz–Bruhat tests on \(M\). The unit coefficients correspond
to the tempered case with trivial Arthur element. A sufficient condition
is that each pair of tests \(f,\chi f\) has a common match giving the two
values by the same transfer formula. Existence of such matches is a
separate input. Tests supported on \(H\) alone satisfy the equality
automatically and provide no information about the other component.

The conclusion `NaturalOn` says \(p A_b=A_c p\) for **every**
\(H\)-intertwiner \(p:\pi_b\to\pi_c\). In particular, projections onto
individual summands commute with the operator. To see the origin of this
criterion, transport \(A_{\delta b}\) back through the twisting isomorphism.
This replaces \(T(f)\) by \(T(\chi f)\), so `ExtensionDeterminationStatement`
identifies the two families on the full group. Schur's lemma controls the
ordinary intertwiners. If \(H\ne M\), the two projections for the order-two
quotient split an \(H\)-intertwiner into ordinary and character-twisted
intertwiners, giving the claimed compatibility.
