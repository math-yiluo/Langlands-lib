# Translated chambers and successive Weyl lifts

For parabolic pairs $P,Q,S$ and lifts $a:P\to Q$, $b:Q\to S$,
write $A:\mathfrak a_Q\to\mathfrak a_P$ for `a.split`. The action on
complex parameters is precomposition by $A$. The finite dimensional
coordinate models give the continuous complex linear equivalence
`a.parameterEquiv`.

`a.NoCancellation b` says that for every restricted root $\beta$ reversed
by $b$, the pullback $\beta\circ A^{-1}$ is positive at the regular
element for $P$. This is the condition needed to use a single translated
chamber for two consecutive integrals. The roots used here are the
restricted roots in `ArchimedeanInversions`. For a product with lift $w$,
`Product.noCancellation_iff` identifies the condition with inclusion of
those pulled-back roots in the inversion set of $w$. The calculation uses
`Product.split_eq`. The pulled-back set is disjoint from the inversion
set of $a$ because the two sets have opposite signs at the transported
regular element of $Q$.

The supporting facts follow from the Lie algebra model of the parabolic
pair. Differentiating the split exponential identity `conjA` at zero
gives $A=\operatorname{Ad}(a^{-1})$ on the split part. Conjugation
transports root spaces and preserves the trace form. In particular,
if $H$ is trace-dual to $\beta$, then $A H$ is trace-dual to
$\beta\circ A^{-1}$. Thus for $\nu\in P.\mathrm{positiveConeTranslate}(c)$
and $\beta$ reversed by $b$, no cancellation implies
$\operatorname{Re}((a\nu)(H))>c$ (`parameter_gt_of_noCancellation`).

Evaluation at any fixed split vector is complex linear and continuous
in the parameter by finite dimensionality. To see nonemptiness of the
translated chamber, take the real form $t B(H_P,-)$ where $B$ is the trace
form and $H_P$ is the regular element. Its value at the dual of each
positive root $\alpha$ is $t\alpha(H_P)$ by symmetry. A common tail of
the ray therefore lies in the translate for every real $c$.
