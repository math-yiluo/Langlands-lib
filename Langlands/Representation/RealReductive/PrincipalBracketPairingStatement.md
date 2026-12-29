# The bracket pairing of a generic nilradical character

Let \(P\) be minimal. Let \(f\) be a real linear form on the Lie algebra
which vanishes on brackets of two elements of the nilradical and restricts
nontrivially to each simple restricted root space.

Take any \(D\) in the split part orthogonal to the split centre with
\(\alpha(D)=1\) for every simple restricted root \(\alpha\).
`PrincipalBracketPairing` asserts the following properties for the
integer eigenspaces \(\mathfrak g_k\) of \(\operatorname{ad}D\).

* The positive eigenspaces lie in the nilradical.
* The form vanishes on \(\mathfrak g_k\) for \(k>1\).
* For \(k>0\), every nonzero \(X\in\mathfrak g_k\) admits a
  \(Y\in\mathfrak g_{1-k}\) with \(f([X,Y])\ne0\).

This is a derived input to `GradedBracketPartners`. Such a \(D\) exists
by `simpleRootCoordinates` for a minimal parabolic. Every positive root
has positive integral value on \(D\) by `exists_sum_simpleRestrictedRoots`,
so the positive integer eigenspaces cover all positive root spaces.
Use the positive trace form to represent the
restriction of \(f\) in degree one. The adjoint of the representing vector
acts injectively on positive degrees by `PrincipalLowering`. Trace
invariance converts this injectivity into the pairing assertion. The same
injectivity and the nilradical bracket hypothesis force vanishing in the
higher degrees.
