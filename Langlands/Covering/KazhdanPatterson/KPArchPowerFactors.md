# Archimedean power factors in the trace formula

Over a totally complex number field, `HasArchPowerFactors C μ R j f u`
requires the linear and cover tests at every infinite place to be the
matching powers of index $j$ with radii $R$ and common complex model Haar
measure $\mu$. Index $j$ corresponds to $j+1$ factors. The finite tests are
unrestricted. The lemma `extend` adjoins the required infinite factors to
any two families on the finite places by case distinction on places.

The following results connect these local prescriptions to the global
formulas.

* `infiniteMatch` applies `ComplexPlace.powers_match` to each rational
  class whose $n$th power is regular elliptic, hence regular semisimple.
  `kpTraceInfiniteMatch.of_trivial_sign` supplies compatible signs with
  trivial component at every complex place.
* `linearTensor` and `coverTensor` identify the archimedean products with
  `archLinearPower` and `archCoverPower` by substitution of the prescribed
  factors.
* `input` uses `ComplexPlace.coverPower_input` to obtain the local smooth,
  compactly supported, anti-genuine tests. `smooth` combines their smooth
  slices with local constancy at all finite places. In positive rank
  `localTest` and `linearSmooth` apply the corresponding linear input lemma
  for continuity, support and smoothness after evaluation.
* `convolution` supplies `kpTraceArchConvolution` at index $j+1$ for any
  family of local Haar measures. The two local factors have indices $0$ and
  $j$. Their convolution differs from the prescribed factor by the positive
  scale from `ComplexPlace.coverPower_scaled`, which is nonzero in $\mathbb C$.
