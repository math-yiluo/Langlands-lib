# Pointwise derivative limits on open sets

`Langlands.Analysis.pointwiseDerivativeLimitOn` localizes pointwise
identification of derivative limits to an open subset of the real line.
The functions and their limit are continuously differentiable on the set.
The pointwise limit of their derivatives is continuous there.

At each point \(x\) of the open set, choose a smooth real bump function
\(b\) supported in a ball contained in the set and equal to one near \(x\).
The map \(t\mapsto x+b(t)(t-x)\) lands in the open set and agrees with the
identity near \(x\). Compose with this map to apply the whole-line
`pointwiseDerivativeLimit`, then transfer its derivative back to the
original function near \(x\).
