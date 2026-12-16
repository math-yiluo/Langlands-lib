# The identity component of a complex orthogonal group

`Langlands.QuadraticForm.complexOrthogonalConnected` proves
`ComplexOrthogonalConnectedStatement`. For a quadratic form \(Q\) with
nondegenerate polar form on a finite-dimensional normed complex vector space
\(V\), the identity component of `actions Q` equals `properActions Q`.
Both sets carry the topology of pointwise convergence inherited from
\(V\to V\).

## The determinant on the identity component

Fix a basis \(b\). For any function \(f\colon V\to V\), let \(D(f)\) be the
determinant of the matrix whose column \(j\) gives the coordinates of
\(f(b_j)\) in \(b\). Each entry is a point evaluation followed by a continuous
linear functional. Hence \(D\) is continuous. For linear \(f\), the basis
identities `det_comp` and `det_self` give \(D(f)=\det f\).

By `det_sign_of_isometry`, the image of the identity component under \(D\)
is contained in \(\{1,-1\}\). This image is preconnected by continuity and
discrete by finiteness. It contains \(D(\mathrm{id})=1\), so every isometry
in the component has determinant one.

## Cancelling reflections in pairs

By `exists_even_reflectionWord`, every determinant-one isometry has an
even reflection word. The empty word acts by the identity. For the induction
step, write the word as \(x,y,\ell\) and let \(T\) be the action of the tail
\(\ell\). Since `reflectionWord` applies reflections in list order, the
word acts by \(T\circ r_y\circ r_x\).

By `preconnected_reflections` the set of reflections is preconnected. Its
image under \(f\mapsto T\circ r_y\circ f\) is preconnected too. Indeed, at
each vector this map is evaluation followed by the fixed continuous linear
map \(T\circ r_y\). The image lies in `actions Q` and contains both the
original word and \(T\), since choosing \(f=r_y\) cancels the two reflections.
The tail has even length, so by induction \(T\) belongs to the identity
component. The whole preconnected image then lies in this component.
This argument includes dimension zero, where only the empty word occurs.

## Relation to Appendix E

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, Appendix E.1, pp. 196–197,
use a product of orthogonal and symplectic factors in their comparison of
centralizers. The theorem supplies the component calculation for an individual
complex orthogonal factor. The proof derives it from the Library's reflection
results independently of the parameter and character theory.

The cited edition is `agikms-2410-13504-v3-pdf` (arXiv:2410.13504v3), SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
