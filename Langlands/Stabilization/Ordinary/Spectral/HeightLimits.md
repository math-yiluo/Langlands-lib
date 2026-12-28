# Weak limits under semi-global height integration

This is a derived sufficient condition for computing the compound spectral row in Arthur, *A stable trace formula I*, §6, pp. 88–89, in the setting of Proposition 6.4 and (6.6). The splitting with integration over heights is that of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.4.6, pp. 1197–1198, with local comparison as in X.4.7–8, pp. 1198–1200. The extra dominated convergence hypotheses below specify one way of passing to the limit in that splitting.

Fix a `CompoundBranch` $C$ and a `HeightLimit` $U$. The latter gives a linear form on each local orbital quotient at each point $h$ of the height integration space, with the measure and height map from `C.Q`. For a tuple $m$ of local Levi subgroups, `WeakAt` requires that on each local orbital class the endoscopic evaluation at $(z,\operatorname{height}(h)_v)$ tend to the specified form as $z$ tends to zero through the regular set. The exceptional null set may vary with the class and place.

For the ordinary test $f$ at an intermediate Levi $g$, `orbital` is the tensor $q_m$ obtained from the orbital class of the corresponding global test by the constant term at $m$. `integrand` evaluates the tensor of the regular invariant forms on $q_m$. `Dominated` requires an integrable majorant for its absolute value, valid almost everywhere for each sufficiently near regular parameter. `value` integrates the evaluation of the limiting forms.

Under `WeakAt` and `Dominated` just for $d(g,m)\ne0$, `row_integral` proves

$$
 C.T.\mathrm{row}(g)(f)=\sum_m d(g,m)\int
   \left(\bigotimes_v U(h,v,m_v)\right)(q_m)\,d\mu(h).
$$

`tensor_limit` first treats scalar multiples of pure tensors. Finiteness of the place set gives almost everywhere convergence at all component classes of that tensor. Eventual local comparison converts the endoscopic evaluations to the invariant ones, and the finite product converges. Addition in the tensor product then gives the result for $q_m$. `integral_limit` uses regular integrability from the comparison data for measurability and applies dominated convergence. Terms with zero splitting coefficient vanish separately. The semi-global recursion computes the regular global evaluation by this finite sum of integrals. Uniqueness of the limit, using that zero belongs to the closure of the regular set, identifies it with the row supplied by `CompoundDescent.invariant_limit`.

The weak limits, bounds and underlying comparison data are hypotheses. This argument supplies neither the analytic estimates for general weighted characters nor a construction of the local transfers.
