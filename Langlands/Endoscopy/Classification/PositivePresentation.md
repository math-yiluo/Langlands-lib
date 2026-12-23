# Positive exponents in standard coordinates

`PacketTable.PositivePresentation` describes the parameter side of positive parabolic induction for an [enlarged classical parameter](ExtendedParameters.md). It is derived from Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 43–45, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §2.5, pp. 32–33. Arthur uses the intermediate range where the associated induced GL representation is irreducible and unitary. Mok uses the enlarged range. This decomposition alone makes sense before any such GL test.

Choose a nontrivial Weil norm invariant under the family conjugation. Write the standard representation in the form
$$
  \psi_0\oplus \bigoplus_j |\cdot|^{s_j}\rho_j
         \oplus \bigoplus_j |\cdot|^{-s_j}(\rho_j^c)^\vee,
  \qquad 0<s_0<s_1<\cdots .
$$
The residual parameter $\psi_0$ is a bounded Arthur parameter in the same family. `Index.sameWeil` identifies the Weil groups by the equality of fields. Each `PositiveFactor` has a bounded matrix model $\rho_j$ with the trace of its specified multiset of GL blocks. Equal exponents are grouped into one factor, preserving multiplicities. `split` must intertwine the full Weil and two special linear actions. The negative part uses the inverse transpose after [family conjugation](../CoTempered/MiddleParameters.md).

Computing the dimension from `split` gives `balance`. The residual degree and each GL degree are strictly smaller because at least one positive factor occurs and all have positive dimension. In particular `residual_relations` uses only the smaller-degree conclusions. This argument also covers the split even torus endpoint with zero residual degree and first GL degree one, without requiring a [proper connected Levi](StandardDegree.md).

`langlands_iff` checks the action of the Arthur factor through `split`. Projection onto the residual summand and each positive summand detects triviality there. Conversely triviality on these summands gives triviality on the negatives as conjugation fixes the Arthur coordinate and the twists are one on it. The criterion follows from the Langlands image description. The construction assumes a presentation and does not assert its existence, uniqueness or a packet identity.
