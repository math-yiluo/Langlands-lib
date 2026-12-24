# Elliptic transfer of height estimates

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3, p. 57,
uses the decay of the endoscopic compact theta term in the unnumbered
identity $\varepsilon_M={}^c\varepsilon_M-({}^c\theta_M^E-{}^c\theta_M)$.
Here we derive the elliptic transfer step in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.3.6,
pp. 965–966, from the transfer and character identities.

The defining equation of VIII.3.4, p. 963, identifies the transfer of
the assembled map with the first map for each relevant elliptic datum.
`TransferChart.Realizes` imposes this identity at each height.
In VIII.3.6(1), p. 965, an elliptic character is a sum of transfers
of stable elliptic characters. For a family $L_d$ of linear forms
on the stable compact quotients, `ellipticPullback` is the linear map
$$
 (L_d)_d \longmapsto T,\qquad
 T(q)=\sum_d L_d\bigl(P.T(P.\mathrm{coord}(q))_d\bigr).
$$
The sum has coefficient one for each datum. Transfer normalization is
part of $P.T$ and the given functionals. The weights of the first maps
are already included in their values. With $\theta$ the assembled map
and $\Phi$ the first maps in height coordinates,
`ellipticPullback_component` obtains the unnumbered sliced character
formula on p. 966,
$$
 T((\theta f)_x)=\sum_d L_d\bigl(\Phi(f,x)_{\mathrm{top}(d)}\bigr).
$$
The slice uses the indicator of the height $x$.

Write $\Lambda$ for the original lattice and $\Gamma_d$ for the
auxiliary height subgroups in the same real space. On
$\Lambda\cap\Gamma_d$ each summand must agree with its auxiliary
coefficient and on $\Lambda\setminus\Gamma_d$ it must vanish.
`rapid_restrict_height` then gives the same bound enlarged to be
nonnegative for each power of each real linear form. The triangle
inequality gives `rapid_sum_height`.

`schwartz_of_assembly` applies this calculation to each functional
with the specified decomposition. `schwartz_of_auxiliary` takes
the auxiliary input of VIII.3.1(4), p. 962, in the form of membership
in `heightClasses` for each auxiliary chart. It tests the auxiliary
classes against the functionals composed with the given projections.
This proves the Schwartz estimate under the indicated hypotheses,
without requiring an identification of the dual period lattices.
