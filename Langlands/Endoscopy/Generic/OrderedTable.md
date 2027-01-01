# Generic pairing from a fixed table of transfers

`OrderedTableStatement` is a conditional nonarchimedean version of the
induction in AGIKMS, Theorem D.1.2 and Corollary D.1.3, pp. 180–181,
using the regular coefficient comparison of Appendix D.3, pp. 182–185.
It combines `OrderedNormalizationStatement` and `OrderedValueStatement`
so that every character identity is imposed on the **base packet**.

Fix a nonarchimedean local field of characteristic zero, a packet table
\(B\), a set \(M\) of keys, and `TablePackets` \(X\) over \(M\). In
particular each key in \(M\) presents its parameter, and its connected
packet at the base datum gives the specified full table packet.
Fix one `Transfers` object \(D\) on the whole table. It includes principal
data for every key, a transfer relation and an ordered choice of factors
and embedding for every sign. Its existence alone asserts no character
identities.

## The step at one key

Let \(x\) in \(M\) be tempered with more than one connected packet member,
and fix a Whittaker datum \(v\). Assume `NormalizedFactors`. For every
nonidentity connected component class at \(v\), choose a connected sign
with the same image in the full quotient, required to be nonzero. For
each such sign require the following.

* The pure ECR2 identity for \(B\)'s packet and \(D\)'s ordered pair holds.
  `ProductCondition` requires either a subsingleton identity component on
  one side or ordered cuts with `ProductRows` and `GridSpan`.
* At the base datum the original choice may be used. Alternatively,
  require a complex unit \(u\) and a bijection of occurrences preserving
  representation labels under which the full pairing at the sign shifted
  by the Arthur element is \(u\) times the base pairing. Matching at the
  new normalization uses \(u f\) in the original relation for a source
  test \(f\).
* For the chosen normalization, `OrderedTestAt` puts both factor keys in
  \(M\) and requires `ProductData` and `TableOrderedInputs` on their
  transported packets. These include the three table charts, germ and
  tensor expansions, the source orbital condition, Whittaker comparisons
  at the chosen source orbit and all indexed factor orbits, invariant
  fibers, symmetries, the Kottwitz relation, the distinguished factor
  normalization and matching tensor tests. The source orbit condition
  already supplies an individual multiplicity bound.

Assume also that at **every** tempered key of \(M\) of strictly smaller
standard degree and every Whittaker datum there is exactly one generic
member, or supply `PrincipalAt` throughout that range. `PrincipalAt`
allows a singleton packet on a subsingleton group or requires ECR1
together with `PrincipalCalibration` at the indicated datum.

Then each Whittaker space at \(v\) has dimension at most one, exactly
one member is generic, and its pairing is identically one.

## Descent below a bound

For \(N\) a natural number, `OrderedBelow` requires, at every tempered
key of \(M\) of degree strictly below \(N\) and every datum, `PrincipalAt`
for singleton packets and `NormalizedFactors` for larger packets.
The same conclusion holds throughout this range. In particular no ECR1,
ECR2 or local intertwining identity at degree \(N\) is a premise.
The comparison hypotheses, including compatibility for changes of datum,
remain explicit in this reduction.
