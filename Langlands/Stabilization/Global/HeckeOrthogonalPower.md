# The split centre of the even orthogonal triplet

`HeckeOrthogonalPowerStatement` verifies the positive-centre calculation
for Arthur's supplementary case in *The Endoscopic Classification of
Representations*, §3.2, pp. 136–137. This controls the height variable of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II,
X.5.1, pp. 1204–1206.

Work over a number field \(F\), with \(m\geq 0\) and \(d\in F^\times\).
The connected group is `EvenOrthogonal.MatrixModel.scheme m d`. Its
quadratic space has \(m\) hyperbolic planes and a plane with pairing
matrix \(\operatorname{diag}(2,-2d)\). The equivalence `coordinates`
uses `MatrixModel.equiv` and `Comparison.specialEquiv` to express the
rational points as determinant-one isometries of this space. It puts the
discrete topology on the field locally to use the point equivalence and
then forgets the topology.

`Represents` specifies the algebraic twist by its action on rational
points. It acts by conjugation by a rational isometry \(r\) of determinant
\(-1\). The Hecke datum and the adelic discrete model must have the same
twist.

## The square of the twisted product

Write \(\varepsilon\) for reflection in the trace-zero coordinate of the
plane. For \(z\) central in \(\mathrm{SO}\), its conjugate by \(\varepsilon\)
is central in \(\mathrm{SO}\) too. Conjugation by \(\varepsilon\) exchanges
the two commuting factors of
\[
  w=(\varepsilon z\varepsilon^{-1})z .
\]
Thus \(w\) commutes with both determinant components of \(\mathrm O\).
The same product results for \(r\), since \(r=b\varepsilon\) with
\(b\in\mathrm{SO}\). These steps use the component decomposition in
`EvenOrthogonalComponentProof`.

To show \(w^2=1\), take any vector \(v\) with \(B(v,v)\ne0\) for the
symmetric pairing \(B\). The reflection
\[
  x\longmapsto x-\frac{2B(x,v)}{B(v,v)}v
\]
commutes with \(w\). Applying the commutation relation to \(v\) gives
\(wv=cv\), and isometry gives \(c^2=1\). If \(B(v,v)=0\), take the first
coordinate vector \(u\) of the plane. At least one of \(v+u,v-u\) is
nonisotropic since the sum of their norms is \(2B(u,u)\ne0\). Linearity
gives \(w^2v=v\) in this case as well. This argument includes \(m=0\),
when the special orthogonal group itself is a torus.

The image of each rational point of the central split component is
central in \(\mathrm{SO}(F)\). We obtain `HeckeCentralPower.Killed`
with exponent two. `HeckeCentralPower.comparison` gives inversion on the
positive split centre \(A^+\), a subsingleton invariant height space, and
\(D.X\cap A^+=1\). If the test subgroup \(D.X\) lies in \(A^+\), both it
and its central character are trivial. The result leaves arbitrary
characters on the rest of the centre unrestricted.
