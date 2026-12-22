# Central averaging of the almost compact output

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.2.2, pp. 957–958, defines the stable map for a central extension by
choosing a compact lift and integrating the output against the central
character. `CentralAverageStatement` gives this integral on coordinates of
the output, with the central Haar measure explicit.

Let $Z$ be a locally compact Hausdorff abelian group acting on $\Gamma$,
$\chi:Z\to\mathbb C^\times$ a continuous character, and $T$ a linear map
from compact inputs $X$ to functions on $\Gamma$. In the application,
$Z=C_\natural(F)$ and $\Gamma$ indexes the output evaluations on the
extended Levi. The function $H$ is the height projected to the extended
ambient group. `HeightControl` requires the following properties.

* The input pieces $\mathrm{cut}_a x$ vanish outside finitely many $a$ for
  fixed $x$, and $Tx(\gamma)=T(\mathrm{cut}_{H(\gamma)}x)(\gamma)$.
  This is the single-height form of VIII.1.6(3) for the stable map.
* Each fibre of $z\mapsto H(z\gamma)$ is compact and $Tx(z\gamma)$ is
  continuous in $z$.

Then the central restriction has compact support and the integrand is
integrable. Suppose the projection $P$ and translations $\tau$ satisfy
`CentralRelations` in [StableTransport](StableTransport.md), and
$T(\tau_z x)(\gamma)=Tx(z^{-1}\gamma)$. There is a unique linear map
on the projected inputs satisfying

$$
 F(Px)(\gamma)=\int_Z Tx(z\gamma)\chi(z)\,d\mu(z).
$$

It transforms by $\chi(z)^{-1}$ under $\gamma\mapsto z\gamma$ and is
unchanged when $P$ and $\mu$ are rescaled together by a positive finite
scalar. Lean also gives the formal scaling identity for all extended
nonnegative scalars using `ENNReal.toReal` and the Bochner integral
convention. Only positive finite scalars describe changes of Haar measure.
The conclusion concerns coordinate functions. Identifying their image in
the almost compact stable quotient with central character requires the
corresponding realization of those coordinates.
