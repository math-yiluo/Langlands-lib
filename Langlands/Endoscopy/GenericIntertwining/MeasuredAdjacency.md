# A common Hilbert space for the adjacent comparisons

This construction implements the compact adjunction input to the
common-Levi reduction of AGIKMS v3, §1.7 and §§2.1–2.3. It concerns
the use of the adjacent comparison with Arthur, §2.3, pp. 82–83,
(2.3.8)–(2.3.10) and Proposition 2.3.1 under its induction hypotheses.

For a compact open subgroup $K$ and an invariant positive form $b$ on
the inducing space $V$, `CompactRestriction.Space` is
$L^2(K,\widehat V_b)$ for Haar probability on $K$. Every parabolic uses
this same Hilbert space. `CompactRestriction.continuous` restricts a
smooth section to $K$ and embeds its values in the completion. These
functions are locally constant, hence continuous. The passage to $L^2$
is injective on continuous functions because Haar measure gives positive
mass to every nonempty open set. Restriction itself is injective by
the Iwasawa decomposition. `exists_embedding` proves both injectivity
and the inner product formula, using the identification of Haar
probability on $K$ with the pullback of ambient Haar measure normalized
on $K$.

`PairAssembly.WeylWeights.measuredAdjacency` constructs `AdjacentData`
over the base field. It assumes smoothness and an invariant positive
form, a real direction, the indicated nonvanishing exponents and
centered dual pairs, height data and meromorphic entries. For each
outward adjacent edge it requires `PairedIntegrals` at points accumulating
at some parameter, possibly different for each edge. This includes the
compatible radical coordinates and the two reflected integral
realizations. `PairedIntegrals.pairing` proves the edge adjunction there.
The output supplies the embeddings, their injectivity and adjunction
used by `AdjacentData.ordinary` and `AdjacentData.exceptional`. The wall
coefficient comparisons and the remaining Whittaker hypotheses of those
two results are separate inputs.
