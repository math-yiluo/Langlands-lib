# The compact link calculation in the twisted orbital chart

This specializes the subtraction in `WeightedDifference` to a common
strongly regular point $p$ of a twisted Levi $\tilde M$ and the ambient
space $\tilde G$. The two original rows are those of `TwistedRows`
on the normalized source quotient. The inputs are the compact recursion
and the data for individual transfers used in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.1.5,
VIII.1.9(1) and (3), VIII.3.9 and VIII.4.1(i).

`LinkData` uses a finite partially ordered family of orbital charts with
a bottom and a top. Its application is to the interval of Levis between
$\tilde M$ and $\tilde G$. `top` identifies compact classes at the top
with ambient compact classes and `bottom` identifies almost compact classes
at the bottom with almost compact Levi classes. The fields `atTop`,
`atTopE` and `atBottom` specify the required compatibility of the forms
with these identifications.

On the ordinary side the compact integrals and compact theta maps satisfy
the recursions for the same compact $\phi$ system. The initial weighted
integrals expand against the invariant rows using ordinary $\phi$.
On the endoscopic side `computes` evaluates the compact form on every
presentation by transfers of stable geometric distributions from the
Levi data of the given comparison. `single` requires either the principal
recursion and stable projection or the stable transferred expansion and
coefficient assembly of `LinkExpansion` for each stable input. These are
hypotheses on the individual terms. The comparisons in `proper` and
`above` apply respectively to weighted rows below the top and theta maps
above the bottom, as in VIII.4.4, pp. 976–977. Both diagonal theta maps
are the inclusion of compact classes.

`TwistedLinksStatement` assumes the source stability laws, the ordinary
and endoscopic link statements, the weighted difference statement and
the compact class criterion. For every ambient compact class $f$, put
$\gamma$ equal to the normalized Levi mass at $p$. It asserts

$$
I^{\mathcal E}(\gamma,f)-I(\gamma,f)
 = {}^c I^{\mathcal E}(\gamma,f)-{}^c I(\gamma,f)
 + I^{\tilde M}\bigl(\gamma,
      \text{ordinaryTheta}(f)-\text{endoscopicTheta}(f)\bigr).
$$

The two theta maps here are transported back to the source coordinates.
The sign follows by moving the bottom term from the compact difference
to the other side. As explained in `WeightedDifference`, this gives
the opposite order to the definition of the auxiliary function after
VIII.4.4(5) on p. 977 and keeps the order of the weighted defect in
VIII.4.4(1). No compact support assumption is needed for this equality.
