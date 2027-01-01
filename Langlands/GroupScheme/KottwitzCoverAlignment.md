# Aligning a geometric comparison of quasi-split groups

`KottwitzCoverComparison.geometric_alignment` extends the use of
`quasiSplitInnerAlignment` to an algebraic closure $\Omega$ of a field
$k$ of characteristic zero. Given quasi-split $G,H$ and an inner comparison
$e$ over $\Omega$, it obtains a rational isomorphism $l:G\simeq H$ and
$c\in G(\Omega)$ such that $l=e\circ\mathrm{Int}(c)$ on every test over
$\Omega$.

First `galois_model` converts $e$ to an actual isomorphism after base
change. The finite model from `Descent.FiniteStage.isoModel` and its
recovery identity `IsoModel.localIso_refine` give a local family over a
finite intermediate field. Refinement to its normal closure produces a
family $f$ over a finite Galois extension $E/k$ recovering exactly $e$.

For each $\sigma\in\operatorname{Gal}(E/k)$, lift $\sigma$ to $\Omega$
and choose a geometric conjugator. There are only finitely many choices
to make. In `common_field`, `Cocycle.exists_finite_factor` puts each point
over a finite field. Take the normal closure $M$ of the compositum of
those fields and $E$ inside $\Omega$.

For $\tau\in\operatorname{Gal}(M/k)$ use the conjugator chosen for
$\sigma=\tau|_E$. After pullback to $\Omega$, the discrepancy of the
refined $f$ depends only on the restriction to $E$, by `arrow_coverMap`.
Thus the lift of $\sigma$ gives precisely the needed equality.
`descend_conjugation` verifies the equality on an arbitrary test over $M$
by pulling that test back along $\operatorname{Spec}\Omega\to\operatorname{Spec}M$.
The projection is flat and surjective, hence an epimorphism. This proves
`inner_model`. Applying `quasiSplitInnerAlignment` there and evaluating its
conclusion over $\Omega$ gives the claimed formula.
