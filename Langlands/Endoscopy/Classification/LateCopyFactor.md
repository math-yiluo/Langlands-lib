# Local characters of a pointed automorphic copy

This is a derived local step for the discrete products in Arthur, *The
Endoscopic Classification of Representations*, §7.4, (7.4.7)–(7.4.8),
and Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, §8.4, (8.4.3)–(8.4.4).

Fix an ordinary Hecke stage, discrete data \(D\), and an isotypic part
\(a\). Use the actual pointed irreducible copy `D.copyOf a` in the
canonical automorphic Hilbert space. At a finite place, identify the open
identity subgroup \(H\) of the local group with the place group by the
given topological isomorphism. `placeCopy` is the resulting restriction
of `D.copyAction a`. The hypotheses include total disconnectedness at
the finite places, second countability of the full local group, regular
Haar measure and a `ComponentChoice` (index one, or index two with a
reflection).

`LateCopyFactorStatement` supplies a `CopyFactor` and its two character
identities. The connected label \(\sigma\) embeds in the copy at this
place, and the invariant form on the copy agrees with its Hilbert inner
product. The full label \(\pi\) restricts to a representation containing
\(\sigma\) as a direct summand. `CopyFactor.discrete` uses the resulting
embedding of \(\pi\) into the finite-index coinduction of the action on
this very copy.

Write \(f_H\) for restriction of an identity-supported test to \(H\).
One \(c\) equal to \(1\) or \(1/2\) works for every such test, giving
\(\Theta_\sigma((\operatorname{average} f)_H)=c\Theta_\pi(f)\).
There also exists one function \(C\) of bounded operators on the copy
such that

\[
  \operatorname{tr}(AY)=\Theta_\sigma(f_H)\,C(Y)
\]

whenever \(A\) integrates \(f_H\) against `placeCopy` with the restricted
Haar measure, \(Y\) commutes with this local action and \(AY\) is trace
class. The latter identity applies before averaging. To use it for an
adelic test one must still supply an operator factorization with the
stated properties.
