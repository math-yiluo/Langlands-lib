# Rescaling one ordered matching relation

AGIKMS, Appendix D.1, p. 180 and D.3, p. 183 use a pairing and transfer
with a common Whittaker normalization. `OrderedNormalizationStatement`
is a derived compatibility calculation at a single sign. It does not
establish a Whittaker change formula.

Let \(D\) supply transfers on a packet table \(B\), and fix a key \(x\)
and representative \(s\). Write \(E=D.E(x,s)\) for the ordered datum,
\(L_0=B.\mathrm{packet}(x)\), and \(b\) for the class of \(s+s_\psi\).
No temperedness is needed. For a packet \(L\) at the same parameter
and \(c\in\mathbb C^\times\), `PairingScale` requires a bijection \(e\)
from the occurrences of \(L\) to those of \(L_0\) preserving representation
labels and satisfying
\[
   \langle b,d\rangle_L=c\,\langle b,e(d)\rangle_{L_0}.
\]
This condition holds for \(L=L_0\) and \(c=1\).
Keep the two factors, packets, embedding and twists of \(E\).
In the new matching relation at this embedding, \(f\) matches \(k\)
exactly when \(cf\) matches \(k\) in the original relation.

Assume one of the two identity components in the ordered target is
a point, or that some ordered cuts for \(D,x,s\) satisfy `ProductRows`
and `GridSpan`. The former row condition compares full matches with the
orbital equations and requires their converse on single tensors.
The grid condition concerns the span of the orbital value matrices of
targets admitting a source match. `OrderedResidual.Geometry` on a given
system of cuts implies these two conditions.

Then ECR2 on matching pairs of connected factor tests for \(L_0,E\)
is equivalent to `ProductECR` for \(L\) with the new matching relation,
on all matching product functions supported on the two identity
components. The normalization is local to the chosen sign. Application
at another Whittaker datum requires verification of the pairing rule and
of the matching convention used for that datum.
