# Traces of compact averages on ordered lifts

`Langlands.Endoscopy.Classification.PacketTable.Transfers.orderedDeep` proves
[`OrderedDeepStatement`](OrderedDeep.md). Both conclusions use the assumed
[deep translation identity](../../Representation/Jacquet/DeepTranslate.md).
Write $L_x f(y)=f(x^{-1}y)$ for left translation.

## From the quotient to one cut

Fix a cut $C$ with Levi $M$ and radical $U$ in an open subgroup $H$ of the
packet group $G$. Let $\rho$ be the restriction to $H$ of the selected model
of $\pi$. The lemma `Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup`
gives admissibility of $\rho$. Admissibility of the normalized Jacquet module
$\sigma=C.\mathrm{jacquet}(\pi)$ is a hypothesis.

In `deep_trace` the map $q$ is `Jacquet.Localization.mk` for $\rho$, $U$ and
the trivial character. It is surjective by `mk_surjective`. The lemmas
`ker_mk` and `relations_one` identify its kernel with the Jacquet relations.
The normalized action on this quotient satisfies
\[
  \sigma(m)q(v)=\delta_U(m)^{-1/2}q(\rho(m)v)
\]
by definition, with precisely the weight `C.weight` used by the level $T$.
Taking the identity endomorphism on each space therefore meets the descent
condition in `Jacquet.DeepTranslateStatement`. For all sufficiently large $n$
this identifies the trace on $H$ of `T.lift` with the trace on $M$ of
$L_{b^n}f$.

The measure `Cut.measure` on $H$ is the restriction of the packet Haar
measure. Apply `Tempered.cosetRestriction` to `T.lift` with representative
$1$ and identity twist. The coset test reduces to extension by zero, and
$\pi(1)=1$. Using `twistedDistribution_one` in the two comparisons gives
\[
  \Theta_\pi(C.\mathrm{deep}(T,n))=\Theta_\sigma(L_{b^n}f)
\]
eventually, with the specified measure `C.dm` on $M$.

## From one cut to the ordered comparison

For a supported source test, `CompactAverages` supplies a level and an
eventual equality to its compact average extended by zero. Intersect this
range of powers with the range from `deep_trace`. Evaluating `Cuts.levi`
on `Finsupp.single π 1` gives the individual Jacquet trace by
`Finsupp.linearCombination_single`.

For a target label $z$ and test $k$, the same hypothesis supplies central
coordinates $d_z=(b,c)$, a finite decomposition $k=\sum_j f_j\otimes h_j$
and levels for both factors of every summand. Fix the two irreducible
labels. Applying `eventually_all` to each finite family of single-cut
comparisons and intersecting with the range of the target lift formula
makes all identities valid at once. The threshold may depend on the labels
and the test.

The pointwise computation `left_tensor` gives
\[
  L_{d_z^n}(f_j\otimes h_j)=(L_{b^n}f_j)\otimes(L_{c^n}h_j).
\]
By `Distribution.tensor_apply_tensor` the trace of each lifted tensor is
the product of its two traces. The single-cut identities replace these by
the Jacquet traces on the translated factors. Expanding `OrderedCuts.jacquetPair`
and evaluating the two singleton combinations identifies this product with
the corresponding term on the Levi side. Linearity sums the terms and
retains the scalar $\chi_z^n$ from the target lift. This proves both clauses
of [`TestLifts.Character`](OrderedLifting.md) for the given compact averages.
