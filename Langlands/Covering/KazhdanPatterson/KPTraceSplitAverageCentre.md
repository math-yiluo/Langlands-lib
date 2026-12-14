# Central averages on a split quotient

Suppose $e:G\simeq P\times M$ is an isomorphism of topological groups and $P$
is commutative. The centre of $G$ is identified with $P\times Z(M)$ by
`kpTraceSplitCentreEquiv` in the direction from the product to the centre.
The map `kpTraceCentreSnd` takes a central element to its $M$-coordinate.
The pushforward of the product of Haar measures $\alpha$ on $P$ and $\nu$
on $Z(M)$ is the Haar measure `kpTraceSplitCentreMeasure` on $Z(G)$, denoted
by $\lambda$ here.

For $k$ continuous of compact support on $G$, put
$k_0(m)=\int_P k(e^{-1}(p,m))\,d\alpha(p)$. Given a continuous character
$\omega$ on $Z(M)$, `kpTraceSplitAverage_centerAverage` proves
\[
 \int_{Z(M)} k_0(z(e g)_2)\omega(z)\,d\nu(z)
 =\int_{Z(G)} k(wg)\omega((e w)_2)\,d\lambda(w).
\]
The proof uses closedness of the centre to obtain compact support of the
integrand on the right, changes to product coordinates and applies Fubini.
Right translation in $P$ absorbs the first coordinate of $e g$.

`kpTraceSplitAverage_central_product` then uses the restricted product argument
of `KPTraceCentreProduct`. It assumes common local coordinates for translating
the test, character and a reference function $B$ at a finite set of places.
In these coordinates the test and character values are finite products of
$\varphi_i$ and $\chi_i$ respectively. The reference factors $b_i$ have
integral one and agree with $\varphi_i\chi_i$ outside the selected set.
Under the stated compactness, continuity, measure and finite support hypotheses,
the central average equals
\[
  \left(\prod_i^{\mathrm{fin}}\int \varphi_i(x)\chi_i(x)\,dm_i(x)\right)
  \int B\,d\lambda.
\]
This separates the normalizing constant from the test and the evaluation point
whenever the same reference function can be used.
