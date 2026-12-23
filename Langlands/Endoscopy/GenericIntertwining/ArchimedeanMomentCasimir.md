# The Levi Casimir on smooth moments

For a Hilbert representation $\pi$ of a real reductive group and a family
of endomorphisms $d(X)$ of a complex vector space $E$, `smoothHomDerivative`
acts on $\operatorname{Hom}_{\mathbb C}(E,\pi^\infty)$ by
$$
 T\longmapsto d\pi(X)T-Td(X).
$$
`smoothHomCasimir` contracts pairs of these operators against the regular
trace basis and its dual.

For a Weyl lift $w$ and shift index $j$, take $E$ to be the nilradical
coefficient space, $\pi=w\sigma$ on the target zero Levi, and $d$ the
left translation derivative on $E$ restricted to that Levi. `smoothMoment`
maps an input section $F$ at the shifted parameter to the linear map
$$
 T_F(e)=\operatorname{ev}_1\big(J(\nu)(eF)\big)
$$
with values in $\pi^\infty$. Here $J$ is `integralFamily`, set to zero
outside the initial region. The smooth evaluation is `leviEval` and its
underlying Hilbert vector is `integralMoment`.

The identity `smoothMoment_derivative` follows by moving the derivative
through evaluation and the intertwiner and applying the product rule to
$eF$. The term from differentiating $e$ moves to the other side with a
minus sign. Summing products gives `smoothMoment_leviCasimir`. Applying
`map_aeval_apply_of_intertwines` then shows that any polynomial annihilating
`smoothHomCasimir` gives a Levi relation for every moment of this index.

Under the measure and opposite representative hypotheses of
`continuationOfCasimirAnnihilators`, `continuationOfSmoothCasimirs`
constructs a continuation assuming two kinds of monic relations. One
annihilates the inducing Casimir on $\sigma^\infty$, and one for each $j$
annihilates the Hom Casimir above. Neither depends on $\nu$. The first
relation transfers by `aeval_indCentral_eq_zero` and the second by
`integralMoment_aeval_eq_zero`.
