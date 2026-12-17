# Block operators on the original tensor space

Fix a $p$-adic field with its canonical topological data, a block shape $B$
of size $N$, a permutation $\sigma$ of its blocks and inducing representations
$\pi_i$. The block model of `NormalizedIntertwining.Basic` carries values in
$V=\bigotimes_i V_i$. The target for a permuted block induction uses
$V'=\bigotimes_i V_{\sigma^{-1}i}$. The Weyl action on the inducing
representation in AGIKMS §1.7 instead keeps $V$ on both sides.

`standard` and `weyl` instantiate the parabolic and lift of `Models` with
actual block matrix groups. The lift is `weylRepresentative`, including
its diagonal sign matrix. Its Levi conjugation law is
`Unnormalized.mem_leviSubgroup_iff_conj`.

`source` identifies the block induction with the full parabolic induction
of the embedded tensor action, for any block parameter. The radical is
unimodular, so the full half modulus factors through the Levi. Composing
this equality of inducing actions with `leviTwistedInducingEquiv` gives an
identity on values. Applying smooth induction proves `source_eval`.

`reindex` is the equivalence `Unnormalized.weylConjEmbeddedEquiv` from the
conjugate Levi action to the permuted one. For a block intertwiner $A$,
`operator` first inverts `source`, applies $A$, then uses `source` for the
new shape and undoes `reindex` pointwise. For every block section $f$,
`operator_eval` proves the formula

$$ (\operatorname{operator}(A)(\operatorname{source}(f)))(g)
      =\operatorname{reindex}_\sigma^{-1}((Af)(g)). $$

This follows by cancellation of the source equivalences and the tensor
formula for `weylConjEmbeddedEquiv`. In particular `operator_integral`
substitutes $g=\tilde w_\sigma x$ in this equality. Under the block integral
hypothesis it proves the smooth weak integral identity with the same
`inversionMeasure`, the pushforward of the product of the supplied field
measures. The quotient here uses the conjugated target radical
$\tilde w_\sigma^{-1} N_{\sigma B} \tilde w_\sigma$ and the source radical.
No comparison between different Haar normalizations is assumed or proved.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.7 p. 24 and §1.8 p. 27. This is a model comparison for the actions and
integral in those sections. The explicit tensor permutation arises from the
Library's block realization.
