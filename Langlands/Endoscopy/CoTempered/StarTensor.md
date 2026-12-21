# Weil labels and signs of co-tempered good blocks

`StarTensorStatement` derives the sign and length comparisons used for the
good-parity induction in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§7, especially §§7.1–7.2.

Fix a one-block presentation with `StarKeyData`. The ambient and inducing
keys are presented and co-tempered, and the inducing parameter has no bad
part. `StarTensorData` gives tensor models for the good summands, identified
by their traces, and a common sign $\epsilon$ for the corresponding Arthur
pairings. The distinguished GL factor is of the required type exactly when
it admits the same sign. The conjugation is trivial in the ordinary case
and uses the chosen Weil lift in the unitary case.

The conclusion gives `StarGoodBlocks` with exactly those tensor models. In
particular the Deligne length of the distinguished factor is one, the
swapped inducing parameter is tempered, and the first tensor factors have
trivial Deligne action and self-dual or conjugate-self-dual Weil action.
For a good summand whose Weil class agrees with that of the distinguished
factor, the latter is of the required type exactly when their Arthur lengths
have the same parity. Two good summands on the same Weil class also have
congruent lengths modulo two.
