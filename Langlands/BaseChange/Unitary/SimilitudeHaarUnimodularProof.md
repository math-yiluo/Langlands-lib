# Proof that the unramified unitary similitude groups are unimodular

The module `Langlands.BaseChange.Unitary.SimilitudeHaarUnimodularProof` proves the
proposition `Langlands.BaseChange.Unitary.UnramifiedSimilitudeHaarUnimodular` of the module
`Langlands.BaseChange.Unitary.SimilitudeHaarUnimodular`:

```text
theorem unramifiedSimilitudeHaarUnimodular (D : UnramifiedSimilitudeDatum F n) :
    UnramifiedSimilitudeHaarUnimodular D
```

for every characteristic-zero non-archimedean local field `F`, every `n` with `[NeZero n]` and
every unramified similitude datum `D`, with all universe parameters free. The Borel structure
on the similitude groups is `SimilitudeModel.borelMeasurableSpace`, made a local instance
exactly as in the statement module.

## Proof

The work is done in `Langlands.BaseChange.Unitary.SimilitudeModularCharacter`, which proves
for any similitude model `C : SimilitudeModel S n` (with `S` a Hausdorff topological ring)
that `C.normalizedHaar` is right invariant once some unit `s` of `S` has scalar powers
`C.scalar s ^ m` tending to `0` (`SimilitudeModel.normalizedHaar_isMulRightInvariant_of_scalar_tendsto_zero`). The
modular character is trivial on the hyperspecial level, on the diagonal torus (via the
longest Weyl element and entrywise conjugation) and on the unipotent radical (by contraction
under a torus element), hence everywhere by the Iwasawa decomposition
`SimilitudeModel.exists_mul_mem_B`. For the classical local-field decomposition, see
J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33, Part 1
(1979), §3.3.2, p. 51.

The theorem takes such units for the two models of the datum:
`UnramifiedSimilitudeDatum.exists_tendsto_base_scalar_pow` gives one for `D.base` (an element
of `F` of valuation less than one) and `UnramifiedSimilitudeDatum.exists_tendsto_upper_scalar_pow`
one for `D.upper` (its image in `D.extension.L`). The two clauses of the conjunction are then
`D.base.normalizedHaar_isMulRightInvariant_of_scalar_tendsto_zero` and `D.upper.normalizedHaar_isMulRightInvariant_of_scalar_tendsto_zero`.

The proof uses no Cartan decomposition and treats split and non-split coefficient algebras
and every cyclic degree uniformly. It depends on the axioms `propext`, `Classical.choice` and
`Quot.sound` only.
