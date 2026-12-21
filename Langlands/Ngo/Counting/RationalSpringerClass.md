# The class of a twisted affine Springer point over a finite field

`RationalSpringerClassStatement` combines the geometric local cohomology
comparison with the class construction in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §8.2, especially Lemma 8.2.6 on p. 144. It is a
formulation for an integral group action with a specified centralizer
family, as needed for the affine Springer fibre of §3.2.

For finite \(k\) with algebraic closure \(K\), put \(F=k((t))\) and
\(E=K((t))\). There are integral coordinates identifying the completion of
the maximal unramified extension of \(F\) with \(E\). Each lift of geometric
Frobenius then acts by geometric Frobenius on coefficients. In these same
coordinates both `GeometricLocalH1At` and `RationalSpringerClassAt` hold.
The auxiliary `modelValuationExtension` expresses compatibility of the
valuation relations in the form used for the map of valuation rings.

The second assertion gives, for each torus \(T/F\) with a smooth integral
model \(M\) with geometrically connected fibres, the completed point map,
the induced Frobenius \(s\) on geometric twists \(P\), and the compatible
comparison \(a:H^1(F,T)\simeq (P_s)_{\mathrm{tors}}\) with torsion in the
coinvariants. These choices work for every closed immersion \(f:T\to G\)
into an affine group of finite type with a smooth integral model \(N\)
with geometrically connected fibres. Give an action of \(N\) on a separated
scheme \(V\) over the valuation ring of \(F\), a reference section and an
open of \(V\). On the geometric disc supply an invariant map to a separated
scheme and a centralizer family for the pulled back torus model inducing
\(f_E\) at the reference section on the generic fibre.

* The geometric points of the full affine Springer fibre embed in
  \(G(E)/N(\mathcal O_E)\), compatibly with translation by \(T(E)\) and
  the framed loop description. A coset occurs precisely when the inverse
  translate of the section extends to \(\mathcal O_E\) in the original
  model of the space acted on.
* Frobenius on representatives induces a unique permutation \(\delta\)
  of these points. It intertwines the action with \(s\). Points are
  periodic and each element of a twist stabilizer has finite order.
* For a twisted object \((m,p)\) with \(p\delta(m)=m\), any lifts \(g,z\)
  of the point and twist satisfy \(g^{-1}f(z)\tau(g)\in N(\mathcal O_E)\).
  There is an isomorphism-invariant class with values in the neutral fibre
  of \(H^1(F,T)\to H^1(F,G)\). Under \(a\) it gives the class of \(p\),
  and its fibres are the corresponding twisted conjugacy classes of twists.

The integral action and centralizer family are inputs. The conclusion
concerns the class decomposition before taking the weighted mass.
