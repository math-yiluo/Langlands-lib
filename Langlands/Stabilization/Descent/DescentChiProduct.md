# The character product for the second transfer factor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.10, (4), printed pp. 869–870, compute the product of limits of the ratios of the two $\Delta_{II}$ factors. After regrouping the local orbits, the calculation reads

$$
\ell_v=\prod_{j\in J}\prod_{w\mid v}\chi_{j,w}(c_j),\qquad
\prod_{v\in\mathrm{Val}(F)}\ell_v
=\prod_{j\in J}\prod_{w\in\mathrm{Val}(K_j)}\chi_{j,w}(c_j)=1.
$$

Here $J=\Sigma(S)_{\mathrm{res,ind}}/\Gamma_F$, $K_j=F_{\alpha_{\mathrm{res}}}$ for an orbit representative, and $c_j\in K_j^\times$ is the global argument on p. 869. The ratio has the original factor in the numerator and the descended factor in the denominator. The components are evaluated multiplicatively on the projections of the diagonal idele, with values in $\mathbf C^\times$. There are no absolute value or measure factors in this product.

`RootCharacter F` retains the field, its algebra over $F$, the Hecke character and its argument. `below` restricts infinite places by composition and finite primes by contraction. `atPlace` is the product on the fibre, extended by ones elsewhere. `control` includes all infinite places and the union of the finite places used for the character's integral control and the nonunits of the diagonal idele. `places` takes the union of their images in the ground field.

`DescentChiProductStatement` gives support containment and the product formula over every enlargement of the control set in each field. It gives triviality of `localLimit` off `places`, its full product, and its product on any finite $S$ containing `places`. For such $S$ it also gives the limit $1$ of the product of ratios indexed by $S$, assuming the stated local limits along a common filter. This allows constant factors at additional places as on p. 870. The finite index set and character data are inputs. Identifying the local limits with this root formula, choosing the perturbations, and showing the original ratios are trivial away from a sufficiently large set remain separate local and geometric steps.
