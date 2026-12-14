# Detecting the separate term of an interval packet formula

Let the $k>1$ intervals have positive lengths $m_i$ and positive block ranks $d_i$. Translate the fixed local parameters $a_{ij}$ by the phases $q^{-\mathrm i s_i}$ for $q>1$ on the interval centre space. `intervalPacketFactor` is the squared absolute difference between the standard Hecke scalar at the translated multiset and the corresponding scalar at a fixed multiset $A$.

## Derivation

`eulerCoefficientBound_intervalEigenvalues` computes the Euler coefficient majorant as $\prod_{i,j}(1+|a_{ij}|)$, since the phases have absolute value one. `ae_intervalEigenvalues_ne` uses the Haar null fibre theorem `ae_intervalUnramifiedSpectrum_ne` after forgetting the unit structure. Both results apply after pulling parameters back along a quasi-measure-preserving map, since null sets have null preimages.

In `scalarPacketMoments_of_sum`, suppose the squared norm for each word $l$ equals a finite sum of integrals of complex densities $Y_{l,w}$ plus $c_l$. Assume each density is integrable, prepending a letter multiplies all those densities by the same function for that letter almost everywhere, and prepending a letter multiplies the separate term by a fixed scalar for that letter. Induction gives products over the word. Summing over $w$ inside the integral gives `HasScalarPacketMoments` for the density $\sum_w Y_{[],w}$ and coefficient $c_{[]}$. Individual densities need no sign condition.

`satake_eq_of_intervalPacket_sum` combines these results with `satake_eq_of_packet_moments`. The word vectors are formed by successive differences between commuting operators and the scalars at $A$, with adjoints commuting with the operators. The continuous multipliers are `intervalPacketFactor` in the pulled-back coordinates. The separate multipliers are the squared scalar differences at $D$ relative to $A$. A joint eigenvector for $A$ pairing nontrivially with the initial packet forces $c_{[]}\ne 0$ and $D=A$. The Gram formula and the multiplier identities for the word vectors are hypotheses. The result treats a single varying family and a single separate term.
