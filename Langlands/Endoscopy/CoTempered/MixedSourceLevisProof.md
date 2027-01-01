# Realizing the six principal Levi properties at a mixed source

`mixedSourceLevis` proves [the conditional assertion](MixedSourceLevis.md) by
constructing [transport Levi data](../Classification/LocalTransportLevi.md)
for `X.Y.atSource X.groupIndex`. Both charts of the cut complex are thus at
the source. The construction uses the given induction formulas, sign identity,
model and matching hypotheses. It requires no temperedness assumption on the
source.

## Projection and signs

Write $p_s(w)=(b_s,i_s(w))$ for the projection of the Weyl label $w$ of a
reflection-stable cut $s$ to a standard label. Write $w^*$ for the switch
that exchanges orientations when both occur and fixes the label otherwise.
Then $p_s(w^*)=p_s(w)^*$. Indeed, away from a merge the projection preserves
the cut and the bit. In the merged case the projection removes the middle
cut and sets the bit to false. The resulting cut has no fixed root, so its
switch fixes that bit. This is the identity `bit_switch`.

The first clause of [the principal sign identity](../Classification/LocalPrincipalSigns.md)
ensures that $p_s(w)$ is standard. Apply the second clause to the indicator
of a fixed standard label $q$. Each inner sum counts the fiber of $p_s$
over $q$, giving `Signs` in the form
$$
\sum_s (-1)^{\operatorname{rank}(s)}\#\{w:p_s(w)=q\}
  =(-1)^{\operatorname{splitRank}(q)}.
$$

## Averaging, descent and Jacquet transfer

`Charts.levisData` takes the ordinary Levi test for $q=(b,i)$ to be a
family of tests indexed by the two bits of $b$. The Jacquet functional is
the average of the characters at $q$ and $q^*$ applied to the corresponding
entries. If $q=q^*$, both terms read the same entry.

For $q=p_s(w)$, matching requires the entry at $i_s(w)$ to match the twisted
test for $w$, and the entry at $i_s(w^*)$ to match it for $w^*$. `Presents`
turns principal matching into matching on the ambient rows. Applying
`MatchesConstants` at both labels gives `Descent`.

Given a transferring virtual character and a family $\psi_w$ of matching
Levi tests, apply `Charts.Jacquet` first to $\psi_w(i_s(w))$ and then to
$\psi_{w^*}(i_s(w))$. In the second application the matching condition
holds because the switch is an involution. Reindex this second sum by the
switch and use `bit_switch`. It now sums the mate terms for the original
$\psi_w$. Both sums equal the same twisted Jacquet character, so their
average gives `TransportLevis.Jacquet`.

## Twisted induction

For `cut_trace`, let $a$ be the target chart of the transport and evaluate
an induced vector $v$ at $a^{-1}(g)$. This evaluation is injective as a
function of $v$ and intertwines right translations. The diagonal and radical
identities identify the chart product with the block parabolic product.
Its Levi projection is the given block diagonal. The root equality in
`TraceCharts` therefore gives covariance with the normalized Jacquet action
and also gives multiplicativity of the root. At a reflection-stable cut,
evaluating the unsigned cut operator at the twisted argument applies precisely
`jacquetOperator` to the original value. Here `diagonal_eval` uses the
stability equality to identify the reflected summand with the original one.

Conversely, pull a covariant function back along $a$ and take the inverse
image of its open right stabilizer. `parabolicProductEquiv` gives covariance
on the whole block parabolic, so `Induction.smoothFunctionOf` constructs a
vector with the prescribed values. This verifies fullness for the
[twisted induction trace formula](../SimultaneousTransfer/InductionTrace.md).
The trace comparison `twistedDistribution_comp_equiv` uses the pushforward
of the target Haar measure along $a^{-1}$, exactly the measure in `cutTerm`.

## Ordinary induction and duality

For each standard $q$ and irreducible $\pi$, choose the virtual character
provided by `Realizable` and extend linearly to define `indJac`. On connected
tests it represents the average of the two oriented induced traces. For each
orientation `ordinary_trace` uses the ordinary induction character formula
and the [common charts](../Classification/AubertCharts.md) to evaluate the
trace by the Jacquet character at the constant term. This proves `Induction`
on basis vectors and hence on finite sums.

For `Dual`, the model's induction identity at component zero and the
relabelling of the ordered cuts give the signed sum of ordinary induced
traces. The mate involution permutes the standard labels and preserves
split rank, which depends only on the cut. Thus `average_sum` allows each
term to be replaced by its average with its mate without changing the sum.
`Realizable` identifies these averages with the chosen characters, and
linearity gives the formula for every finite virtual character.
