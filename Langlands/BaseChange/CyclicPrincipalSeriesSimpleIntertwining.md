# A simple principal-series intertwining integral

Let \(I\) be the standard Iwahori of \(\mathrm{GL}_{m+1}(F)\) and let
\(f\) be \(I\)-fixed in the normalized unramified principal series with
parameters \(z_i\). Write \(x(w)=f(\dot w^{-1})\), let \(s=(i,i+1)\),
and set \(a=z_i/z_{i+1}\) and \(q=|k_F|\). For additive Haar measure
\(\mu\), `simpleIntertwining` evaluates the standard rank-one integral
\(A_s f\) in its convergence chamber \(|a|<1\):

\[
 (A_s f)(\dot w^{-1}) =
 \mu(\mathcal O_F)
 \left[
 \frac{1-q^{-1}a}{1-a}x(w) +
 b_w\bigl(x(ws)-x(w)\bigr)
 \right],
 \qquad
 b_w=\begin{cases}
 1 & w(i)<w(i+1),\\
 q^{-1} & w(i+1)<w(i).
 \end{cases}
\]

The proof writes \(g(c)=\dot s^{-1}(1+cE_{i,i+1})\).
In ascent, \(c\in\mathcal O_F\) ensures that the transvection can move
across \(\dot w^{-1}\) into \(I\). In descent the same argument applies
for \(c\) in the maximal ideal \(\mathfrak p_F\). On the relevant ball
the value is \(x(ws)\), while the spherical section at \(g(c)\) has
value one. Outside that ball, rank-one Bruhat factorization writes
\(g(c)\) as an upper transvection times a diagonal matrix times a
lower transvection of parameter \(c^{-1}\). The lower transvection
moves across \(\dot w^{-1}\) into \(I\). Both the spherical section and
\(f\) therefore acquire the same scalar from the Borel factors.
`simpleIntegrand` expresses this decomposition as the spherical
integrand times \(x(w)\), plus the ball indicator times \(x(ws)-x(w)\).

The proof uses absolute convergence and the value of the spherical
integral from `ComplexSpherical`. Additive Haar scaling by a uniformizer
gives \(\mu(\mathfrak p_F)=q^{-1}\mu(\mathcal O_F)\). Integrating the compact
correction and the spherical part gives the displayed expression.

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, V.4, inverse
restriction and simple intertwining operators (printed pp. 868–870).
The formula computes the standard integral in those coordinates for
use in comparing intertwiner normalizations. [Original paper](https://doi.org/10.4153/CJM-1991-049-5)
