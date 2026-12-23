# Localization kernels for products of dual centres

Arthur, *The endoscopic classification of representations*, pp. 135–137,
passes from (3.2.4) to (3.2.6) by dropping the ratio of orders of two
localization kernels. `HeckeKernelsStatement` gives this reduction under
a condition on the two character modules. It uses the cyclic case of
[`KerOneStatement`](../Coefficient/KerOne.md).

Let \(M\) be a finitely generated abelian group with an action \(\rho\)
of the absolute Galois group of the number field \(F\) having open
kernel. `HeckeCentre.CyclicPieces` asks for finitely many equivariant
factorizations \(M\xrightarrow{p_i}N_i\xrightarrow{u_i}M\) with
\(\sum_i u_i p_i=1_M\). Each \(N_i\) is finitely generated and the
action on it has open kernel and cyclic image. This includes a product
of centres whose individual character modules have trivial or quadratic
action, even if the quadratic fields differ. Torsion is permitted.

The first assertion gives this condition for any cyclic image and
asserts that under the condition the localization kernel for the
complex points of the dual centre is trivial. The reason for using
factorizations is that precomposition on complex points reverses the
maps. On locally trivial classes the identity then factors additively
through the localization kernels for the \(N_i\).

For [`GlobalData`](../Coefficient/Global.md) of an elliptic datum
\(D\), assume this condition separately for the ambient and endoscopic
character modules. The second assertion gives both kernel orders equal
to one, \(k=1\), and
\[
 \iota(G,G')=
 |\pi_0(\kappa_G)|^{-1}
 |\overline{Z}(\widehat G')^\Gamma|^{-1}
 |\operatorname{Out}_G(G')|^{-1}.
\]
Here the middle order is `barredCentreOrder D`. This calculation leaves
the comparison of determinant and component factors to a separate step.
