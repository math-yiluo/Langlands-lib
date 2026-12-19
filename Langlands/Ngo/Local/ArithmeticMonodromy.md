# Arithmetic monodromy at a chosen cameral point

`Langlands.Ngo.Local.ArithmeticMonodromyStatement` extends the monodromy
description of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.7.3, to a group acting on a twisted arc. This gives the root datum
action extending inertia used for the arithmetic comparison of §§3.9
and 8.2.4.

Let \(a\) be an arc on the toral quotient and \(x\) a geometric generic
lift. Assume `HasFreeOrbit` and that all lifts form a free transitive
right Weyl orbit, as in `CameralMonodromyStatement`. For a character \(m\)
write \(p(m)\) for the value at \(x\) of its linear function.

Let \(\Gamma\) act on the separable closure of \(K((t))\) by \(\sigma\),
on \(K\) by \(k\), and on the root datum by \(\delta\). Identify inertia
with a subgroup of \(\Gamma\) on which \(\sigma\) is the usual action
and \(\delta\) is trivial. The action on the closure must take power
series to their coefficient transforms. The equivariance condition on
the arc is
\[
 k_\gamma(a(f))=a(\delta_\gamma(k_\gamma(f))).
\]
On the left the action is coefficientwise on power series. On the
right `invariantScalarMap` changes the coefficients of the invariant
polynomial using \(k_\gamma\) and `invariantTransport` changes characters
using \(\delta_\gamma\).

There is a unique homomorphism \(A\) into the automorphism group of the
root datum satisfying the following conditions. For every \(\gamma\),
\[
 A_\gamma\delta_\gamma^{-1}\in W,\qquad
 \sigma_\gamma(p(m))=p(A_\gamma m).
\]
Its restriction to inertia is `cameralMonodromy` at \(x\). If the twist
and the orbit maps of each \(p(m)\) are locally constant, so is \(A\).
For the translated lift \(x\circ w\), the two displayed conditions
characterize \(w^{-1}A_\gamma w\) pointwise.
