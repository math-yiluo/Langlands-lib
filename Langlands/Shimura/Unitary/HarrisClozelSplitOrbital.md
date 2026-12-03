# The split-place orbital comparison for Clozel's involution

At two split factors identified by a topological group isomorphism `e : H ≃ₜ* G`, the twist
sends `(a, b)` to `(e b, e⁻¹ a)`. Its fixed subgroup is the graph of `e⁻¹`. The norm on the
first factor of `(a, b)` is `a · e b`. `exchangeCentralizerEquiv` identifies the twisted
centralizer of `(a, b)` with the ordinary centralizer of this norm.

For continuous compactly supported functions `φ` on `G` and `ψ` on `H`,
`exchangeTwistedOrbitalIntegral` evaluates the twisted orbital integral of `φ ⊗ ψ` as the
ordinary orbital integral of `φ * (ψ ∘ e⁻¹)` at the norm. It uses Haar measures on the two
factors that correspond under `e`, their product measure, corresponding centralizer Haar
measures and compatible quotient measures. The ordinary orbit map from its centralizer
quotient is assumed to be a closed embedding. In the proof the coordinates `(a, e b)` turn
the twist into the cyclic shift on two entries. The Library's cyclic product quotient and
integral formula then integrate over the first coordinate in each fibre of the product.

`divisionLocalInvolutionContinuous` upgrades the local comparison for the actual division
group to the canonical finite-place topologies. `divisionAdelicInvolution_of_conjugatePair`
identifies the adelic involution on a pair of distinct conjugate local factors with the
exchange twist, using the local component formula, involutivity, and the commutation of
distinct adelic factors. The convolution identity therefore applies in these split
coordinates under the stated measure and orbit hypotheses. This is the split-place
calculation in Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §4.4, printed p. 128.
