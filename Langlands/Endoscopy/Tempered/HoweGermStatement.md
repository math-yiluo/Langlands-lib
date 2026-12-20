# Local character expansion from finite restriction

`Langlands.Endoscopy.Tempered.HoweGermStatement` gives a sufficient condition
for `CharacterGerm.AtOne`, the local expansion used in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Appendix D.3 and D.4, especially the expansion of the two sides in D.4,
pp. 188–189. This is a derived criterion for a linear action. In applications
the space is the Lie algebra and the action is the adjoint action.

Let \(Y\) be a finite-dimensional space over a nonarchimedean local field
\(F\). The Fourier operator \(T\) uses the given nontrivial unitary additive
character, nondegenerate symmetric form and additive Haar measure. Let \(U\)
be a neighborhood of zero and \(L\) its annihilator for this pairing. Take a
sequence of nonzero scalars tending to zero. Assume the group action is
continuous and commutes with field scalars.

* `OrbitalSupport G K Q` requires invariance of \(Q\) and vanishing on
  tests zero on the union of the orbits through \(K\).
* `HoweFinite G L` requires that, for each compact \(K\), the restrictions
  of all such distributions to tests invariant by translations in \(L\)
  lie in one finite-dimensional subspace of the dual.
* `BoundedFourierGerm e T Θ` expresses \(\Theta\) near the identity in the
  chart \(e\) as \(\varphi\mapsto Q(T\varphi)\) with `OrbitalSupport G K Q`
  for some compact \(K\).
* `CharacterGerm.InvariantFiber` uses a continuous invariant map \(\chi\).
  The fiber over \(\chi(0)\) is a finite union of orbits with the distribution
  data of `FiniteCone`. The regular and lower orbital distributions obey
  their respective square homogeneity laws.

Assume Howe finiteness and the invariant fiber conditions, and assume a
bounded Fourier germ for every member of the character family. Then there
are coefficients \(a_{ir},b_{ij}\) such that for each \(i\) there is a
neighborhood of zero on which **all** chart tests satisfy
\[
\Theta_i(f)=\sum_r a_{ir}D_r(T\varphi)+\sum_j b_{ij}D_j^{\rm low}(T\varphi).
\]
Here `InChart e φ f` relates the two tests. `CharacterGerm.withCoefficients`
retains the original orbit data and replaces the two coefficient arrays.
The criterion leaves the bounded Fourier representation, finiteness and
geometry as hypotheses. It gives existence of coefficients without a
uniqueness claim.
