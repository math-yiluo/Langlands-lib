# Equivalent data with compatible lifts

The last paragraph of Langlands and Shelstad, *On the definition of
transfer factors* (1987), §4.4, p. 34, asserts invariance under
equivalence. `Weil.ZEquivalenceStatement` gives the dual conjugation
version for the matching rule on p. 33. It applies over a nonarchimedean
local field of characteristic zero.

Choose ordinary matrix data $D,E$ and simultaneous lifts $z,w$ on the
same groups. Require `EndoscopicDatum.IsEquivalence` for $x$ from $D$
to $E$ and for its image $y$ under the dual inclusion of $z$ from $D_1$
to $E_1$. Thus $x\in\widehat G$ conjugates the first extension onto the
second and satisfies $x s_D x^{-1}\in Z(\widehat G)s_E$. The same
conditions apply to $y$ with ambient dual group $\widehat G_1$. As
explained in `Langlands.Endoscopy.Data.Basic`, this specializes LS
§1.2(iii), pp. 5–6, which also allows a factor in $Z(\xi_E)^\circ$,
the identity component of the centralizer of the target extension in
$\widehat G$, and likewise for the lifted data.

The maps from the lifted inner form and endoscopic group to the
original groups agree. The twist upstairs, the three upstairs pinnings,
the cocharacter identification, reciprocity maps and torus correspondence
are the same. Conjugate the lifted dual torus embedding and the two
lifted Weil sections by $y$. The types of the cocharacter identification
and the embedding depend on the pinnings. The two `HEq` hypotheses give
ordinary equalities once the pinnings are identified.

Use `ZTransferData.IsRelativeFactorValue` with the same absolute value
$v$ on $F$ for both data. The points $g,g'\in G'(F)$ are strongly regular.
The projections of $h,h'\in H_1(F)$ have strongly regular image classes
in the quasi-split form. The reference $(h',g')$ must admit a matching
lift $x'_1$ for each datum. At a matching lift $x_1$ of the first pair,
the convention of §3.7, p. 28, applied upstairs is
$$
 \frac{Q(h,x_1)}{Q(h',x'_1)}
 \Delta_{III_1}(h,x_1;h',x'_1),\qquad
 Q=\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}.
$$
If the first pair has no matching lift, the value is zero by §4.4,
p. 33. The statement asserts equality of two witnessed values at
these same points. This includes the action on dual identifications of
automorphisms admitting such lifts when the data on both levels agree.
The points themselves are held fixed. The statement concerns compatible
lifted equivalences, leaving aside changes of the lifted embedding by
central cocycles, which can introduce characters as described on p. 34.
