# Evaluation under the lifted action

The lift used in Ngô §2.2.3 can be constructed even when the section
does not respect the second action. Write \(c\) for the parameter of
\(j\). Evaluate the comparison \(f\) at \(h^{-1}\epsilon(hc)\) and \(j\).
Its value fixes this point and hence, by commutation, fixes
\(\epsilon(hc)\). Together with \(hc\) it defines `Data.translate h j`.
This construction is natural in the test scheme.

`Data.eval_translate` proves the identity
\[
 f_y(hj) = f_{h^{-1}y}(j), \qquad \chi(y)=hc.
\]
For \(y=g\epsilon(hc)\), both elements are the conjugate by \(g\) of
the element defining \(hj\). This uses equivariance, commutation and
evaluation on the section. If \(y\) is flat over \(Z\), pull back the
orbit map along \(y\). There a suitable \(g\) exists. The projection is
schematically dominant and \(G\) is separated, so the identity follows
before pullback as well.

For the general case use the family of triples \((h,y,j)\) obtained
by pulling \(J\) back along \((h,y)\mapsto h^{-1}\chi(y)\) on
\(H\times Z\). The projection to \(Z\) is flat by flatness of \(J\)
over \(C\) and of \(H\) over the ground scheme. Every triple is a
pullback of the universal one, so naturality gives the stated identity.
