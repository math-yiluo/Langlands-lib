# Universal property of enveloping induction from a compact pair

Let \(E\) be a module for the compact pair \((\mathfrak k_{\mathbb C},K)\)
and \(X\) a \((\mathfrak g_{\mathbb C},K)\)-module. A complex linear map
\(t:E\to X\) commuting with the \(K\) and \(\mathfrak k_{\mathbb C}\)
actions extends uniquely to a complex linear map
\[
U(\mathfrak g_{\mathbb C})\otimes_{U(\mathfrak k_{\mathbb C})}E\longrightarrow X
\]
that intertwines the \(K\) and \(\mathfrak g_{\mathbb C}\) actions and takes
\(1\otimes e\) to \(t(e)\).

This is the tensor induction property of the space in
`CompactEnvelopingInduction`. The enveloping algebra action on \(X\) gives
the extension formula \(a\otimes e\mapsto a\,t(e)\). Commutation with the
compact Lie action gives the balancing identity, and covariance of the
enveloping action under \(K\) gives group equivariance. The induced space is
generated under the enveloping action by the tensors \(1\otimes e\).
Wallach, *Real Reductive Groups I* (1988), §3.9.7, uses the same balanced
tensor construction with the \(K\)-finite functions on \(K\) as coefficients.
