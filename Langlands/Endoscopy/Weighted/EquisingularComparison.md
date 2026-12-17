# Comparing the weighted expansions at a semisimple support

`Unramified.EquisingularComparisonStatement` in
`Langlands.Endoscopy.Weighted` gives a conditional form of the argument
in C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), II.2.2 pp. 261–262, II.2.3(1) p. 263,
II.2.6 p. 270, II.4.2–3 pp. 301–304 and II.4.5 pp. 304–305
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
It retains the terms from larger Levis in order to display the difference
of the two sides before using equisingularity.

## Local inputs

Use the tests, local duals and filters of `OrbitalGerm`. Write $L'$ for
the filter at a stable semisimple class and $L$ for the filter at the
corresponding geometric support on the ordinary side. The two ordinary
Shalika germs $g'$ and $g$ on these duals have image in the respective
local distributions and preserve evaluations test by test nearby.

`LeviGerms.Expands` requires II.4.5(1) on nearby regular generators
$\gamma$ in the form
$$r(\gamma)=r(g\gamma)+P(\gamma),\qquad
P=\sum_{\widetilde L\supsetneq\widetilde M}
 r^{\widetilde G}_{\widetilde L}\circ g^{\widetilde L}_{\widetilde M,O}.$$
The finite family `Larger` includes the ambient Levi when it strictly
contains the starting Levi. Each term has its own target orbital dual.
`Vanishes` is separately imposed when using II.2.3(1). Each germ to a
strictly larger Levi must vanish as a distribution on sufficiently close
regular generators. The neighborhoods may depend on the term.

For the `Tower` of `WeightedForms`, `LiftGerms.Expands` specifies the
corresponding inputs on the auxiliary spaces. At each node, finitely many
disjoint cosets of the chosen central compact open must suffice for the
integrands on the entire local dual and on sufficiently close generators
in the indicated regular locus $V$. On each such coset the ordinary value
is constant, and outside the union it is zero. For each representative
$x$, its translated lift must carry nearby generators into the span of
arbitrarily close regular generators on the auxiliary space. Its diagonal
germ must intertwine with $g'$ on these inputs. These are uniform support
and compatibility hypotheses on the chosen lifts. Integrability of
individual averages alone would not give them.

## Assertions

`CentralSumStatement` replaces the integral by a finite sum under the
coset hypotheses. A coset is the preimage of the compact open under
multiplication by $x^{-1}$, so its Haar measure is one. The unramified
character is constant there, giving the coefficient $\chi(x)^{-1}$.

`StableExpansionStatement` asserts, at each node and for sufficiently
close generators $\delta$ in $V$,
$$s_n(\delta)=s_n(g'\delta)+P_n^{\rm st}(\delta).$$
`stableRemainder` applies exactly the stable subtraction of II.4.2(4)
to the inverse-character sums of the auxiliary $P$ terms. Thus the formula
is designed for induction on the dimension parameter, taking finite
intersections of neighborhoods over both proper endoscopic terms and
central representatives. With the separate vanishing hypotheses it gives
the equality of II.4.5(2) on this locus.

`RegularComparisonStatement` takes finite-dimensional local quotients,
a matching transfer on tests $T$, nearby support of its rows, detection
by the regular locus, the two sets of expansion data and equality of the
weighted forms on every regular generator of the matching family.
For every $\tau$ in the local stable dual and every prescribed
neighborhood it asks for a regular linear combination $\delta$ in that
neighborhood with
$$g'\delta=\tau,\qquad g(T^*\delta)=T^*\tau,$$
$$r^{\mathcal E}(\tau)-r(T^*\tau)=
P(T^*\delta)-P^{\mathcal E}(\delta).$$
Here $P^{\mathcal E}$ uses the same final sum as $r^{\mathcal E}$.
The sign follows by subtracting the two expansions at the regular lift,
where the original values agree. The lifting and commutation statements
in `OrbitalGerm` permit a common neighborhood for this comparison.
When all the larger Levi germs vanish near their supports, the conclusion
also includes $r^{\mathcal E}(\tau)=r(T^*\tau)$, as in II.4.5(3).

In the source application the hypothesis on the corresponding geometric
class must imply equisingularity for every ambient group in the sums.
The statements keep the weighted germ expansion, its vanishing inputs,
the auxiliary hypotheses, and the identification of the regular values
with the normalized group sums separate from the comparison itself.
