# A weighted orbital row at fixed ambient height

Arthur, *A stable trace formula III*, §3, Proposition 3.1(a),
pp. 29–30, uses the difference of weighted orbital integrals in
(3.1). Its regular values are used again in the proof of Lemma 4.3,
§4, pp. 56–57. This module gives a criterion for computing the
corresponding central average by a single ordinary slice. The model
for averaging a lift comes from Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.2.2,
pp. 957–958, the integrals after (1). For related height and
translation identities for the theta operator see VIII.1.6 (3)–(4),
p. 948. The two laws used below are hypotheses on the weighted rows.

Let $C$ be closed and central in $G$ with compact height fibres and
let $\chi$ be a smooth unitary character of $C$. Put
$L_c f(g)=f(c^{-1}g)$ and $P_\chi f(g)=\int_C\chi(c)f(cg)\,dc$.
Suppose a distribution $U$ on compact tests is unchanged by cutting
its argument to height $b$. Then `distribution_slice_average` proves
integrability and the identity
$$
  U((P_\chi f)_b)=\int_C\chi(c)U(L_{c^{-1}}f)\,dc.
$$
Indeed [the compact kernel](OrbitalPeriodization.md) in the two
variables is $\mathbf1_{H(g)=b}\chi(c) f(cg)$. Applying $U$ in the
first variable removes the indicator and gives a Schwartz–Bruhat
function on $C$. Partial integration in the second variable gives
the height slice, and commutes with the distribution.

For a row on the compact orbital quotient of a chart `P`,
`centralWeightedRow` takes the dual of `centralSliceMap` at $b$.
The indices used for the central compact quotient meet every
$C$-orbit. `centralWeightedRow_projection` applies the preceding
calculation to the row composed with passage to the orbital quotient.

Let $Z$ act on the index set of a family $U_i$ of such rows.
Suppose $t:C\to Z$ carries $dc$ to $dz$ and $\chi=\omega\circ t$.
`IsWeightedSlice` at $i$ requires the height cutoff property and
$U_{t(c)i}(L_c f)=U_i(f)$. These conditions pass to differences by
`IsWeightedSlice.sub`. For an ordinary compact class $x$, assuming
integrability of the displayed integrand on $Z$,
`centralWeightedRow_transfer` evaluates the row on the central
projection of $x$ as
$$
  \int_Z\omega(z)U_{zi}(x)\,dz .
$$
This follows by applying simultaneous translation to $L_{c^{-1}}f$
for any representative $f$ of $x$ and changing the measure by $t$.
The projection therefore determines the integral independently of
the lift. The target integrability hypothesis can in particular be
obtained for the defect from `eval_periodizedEpsilon` in
[PeriodizedEpsilon](PeriodizedEpsilon.md).
