# The identity automorphism in the centralizer comparison

`Langlands.Endoscopy.Principal.PinnedFixedCentralizerStatement.identity`
is an internal specialization of the [centralizer statement](PinnedFixedCentralizer.md)
for AGIKMS, arXiv:2410.13504v3, §E.5, Lemma E.5.1, p. 200
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

Given the general statement and a split pinning `p` on an affine complex
group scheme \(G\), it obtains
\[
 Z_{G(\mathbb C)}\bigl(\operatorname{im}(G^\circ(\mathbb C)\to G(\mathbb C))\bigr)
   = Z(G(\mathbb C)).
\]
The pinning supplies smoothness through connected reductivity. The proof
takes `SplitPinning.Iso.refl p` and the identity inclusion `𝟙 G`.
The latter is monic and `SubgroupFunctor.range_id` gives the whole group
functor. By `endomorphismFixedSubgroup_eq_top_iff` this equals the fixed
functor of the identity. Applying the general statement with this
representative and simplifying the composite with `𝟙 G` leaves exactly
`identityComponentι G` on complex points.
