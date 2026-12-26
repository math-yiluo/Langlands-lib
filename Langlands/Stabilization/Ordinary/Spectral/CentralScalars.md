# Central scalars and recovery of proper inducing weights

This is an auxiliary comparison for the ordinary spectral expansion
of Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
motivated by the distributional reformulation of Proposition 10.7
in §10, pp. 144–146. The central operators use the projected tests
of §§1–2, pp. 13–15 and 24–26.

## Exact action on regular labels

For the unitary expansion $E$, `Multiplier` consists of a real function
bounded on the image of the regular proper parameters, with the property
that multiplying the trace of any test by that function gives the trace
of a single test on the entire image. `RegularTraces` asks that each
such label be detected by some test and that every test trace pull back
continuously to the regular parameter space.

Under these hypotheses `continuous_multiplier` writes the value locally
as the real part of the quotient of two continuous traces. The denominator
is the trace of a detecting test and stays nonzero in a neighborhood.

Assume the ambient unitary classes are standard Borel.
`measurable_multiplier` gives almost everywhere measurability for the
proper measure. On each axis the good parameters form a conull, hence
null-measurable, set. Continuity there gives almost everywhere
measurability of the pullback. The graph argument of `BranchIntegration`
descends it to the branch pushforward. Summing over the discrete classes
and Levis with the weights in (3.11) proves the assertion.

`multiplierScalar` takes a measurable version. In `multipliers_separate`,
first select a countable separating family by covering pairs of
parameters with distinct labels by the open sets where a multiplier
distinguishes them. Second countability gives a countable subcover.
Intersect the measurable carrier with a measurable conull subset on
which all selected versions agree with their original values. Restrict
the parameter space to the preimage of this smaller carrier. The
selected versions retain continuity there and still separate the
labels. This order of construction avoids taking an uncountable
intersection of conull sets.

## Operators from the centre

Let $z$ be central in the group at the chosen places and satisfy
the height condition. Write $\omega_\pi(z)$ for the scalar character
of a unitary class there. By `LevelTranslations`, $T_z f(x)=f(zx)$
acts on the trace by $\omega_\pi(z)^{-1}$. For $c\in\mathbb C$,
`centralMultiplier` uses
\[
     \frac{cT_{z^{-1}}+\overline c\,T_z}{2}.
\]
Its eigenvalue is $\operatorname{Re}(c\,\omega_\pi(z))$, bounded by
$|c|$. Taking $c=1$ and $c=i$ distinguishes any pair with different
values of the character at $z$. `FixedCharacterSeparation` asks for
exact bounded real multipliers only for distinct regular labels whose
characters coincide at every such $z$. `centralLocalization` combines
this hypothesis with `RegularTraces` and the preceding construction
to obtain test localization.

## Equivalence on the proper axes

`sumBranches_iff` treats a continuous family on the same ordinary
inducing parameters. Besides the standard Borel, trace and separation
hypotheses it assumes generic Weyl comparison for this family on
proper axes, absolute convergence of its tested axis sums, and
continuity of each ordinary proper weight. Equality to the ordinary
induced term on every test is then equivalent to pointwise equality
of the weights on every proper axis.

For the forward implication, apply `weight_from_branches` with the
localization just obtained. For the reverse implication,
`sumBranches_of_weights` expands the ordinary proper measure integral.
The ordinary coefficient on a generic branch is its inducing weight,
and almost everywhere the induced trace is the branch trace. The
given pointwise equality thus identifies the integrals with the same
Haar measures and Weyl ratios. This direction uses the ordinary
expansion alone and the weight equality. The construction leaves
separation within a central character and the application to transferred
families as additional inputs.
