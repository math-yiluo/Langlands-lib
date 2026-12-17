# Putting the vanishing roots in standard position

`Langlands.Ngo.toralZeroSubsystem` proves `ToralZeroSubsystemStatement`.
For a reduced root datum with finite root set, finite Weyl group \(W\)
and finite free character lattice \(X\), let \(t:X\to k\) be additive.
Assume that \(|W|\) is a unit in the field \(k\). The proof first finds a
rational functional with the same zeros on roots as \(t\). This lets us
use the order on \(\mathbb Q\) even when \(k\) has positive characteristic.

## Detecting zeros in the lattice

Let \(H=\{h\in W\mid t(hx)=t(x)\text{ for all }x\in X\}\).
`ToralZero.orbitSum` defines the integral endomorphism
\[
 A(x)=\sum_{h\in H} h x.
\]
If \(t(\alpha)=0\), then \(t(s_\alpha x)=t(x)\) since the reflection
subtracts an integral multiple of \(\alpha\) from \(x\). Thus
\(s_\alpha\in H\). Right multiplication by \(s_\alpha\) permutes \(H\),
so \(A(\alpha)=A(-\alpha)=-A(\alpha)\). The lattice is torsion-free,
which gives \(A(\alpha)=0\) in `orbitSum_zero`.
Conversely, \(t(A(\alpha))=|H|t(\alpha)\). Since \(|H|\) divides \(|W|\),
its image in \(k\) is a unit. Hence \(A(\alpha)\ne0\) whenever
\(t(\alpha)\ne0\), as proved in `orbitSum_ne_zero`.

In `rational_form`, `RationalSpan.toRat_injective` embeds \(X\) into
\(\mathbb Q\otimes_{\mathbb Z} X\) using a finite basis of \(X\).
Over the infinite field \(\mathbb Q\), `Module.exists_dual_forall_apply_ne_zero`
gives a linear form \(f\) nonzero on the finite family of vectors
\(1\otimes A(\alpha)\) indexed by roots with \(t(\alpha)\ne0\).
Thus \(q(x)=f(1\otimes A(x))\) vanishes on exactly the same roots as \(t\).

## Moving to the dominant chamber

Let \(r\) be the sum of the positive roots. In `dominant`, choose
\(w\in W\) maximizing \(q(wr)\). For a simple root \(\beta\),
`IntegralWeylVector.pairing_positiveRootSum_simple` gives
\(\langle r,\beta^\vee\rangle=2\). Comparing \(w\) with \(ws_\beta\) yields
\[
 q(wr)-2q(w\beta)=q(ws_\beta r)\le q(wr).
\]
Consequently \(\ell(x)=q(wx)\) is nonnegative on every simple root.
Since \(w\) permutes the roots, \(\ell(\alpha)=0\) if and only if
\(t(w\alpha)=0\) for every root \(\alpha\).

Finally, `vanishing_iff` applies to \(t\circ w\) and \(\ell\).
Up to sign, every root is a sum of simple roots with natural coefficients.
If \(\ell\) kills the root, the corresponding sum of nonnegative rational
numbers is zero. Each simple root with positive coefficient must then be
killed by \(\ell\), hence by \(t\circ w\). This expresses the root in the
integral span of the vanishing simple roots. The reverse implication follows
because the kernel of \(t\circ w\) is a \(\mathbb Z\)-submodule containing
all those simple roots.
