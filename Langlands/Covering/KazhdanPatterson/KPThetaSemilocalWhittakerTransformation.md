# Finite-place actions and the Whittaker transformation

The local covers at distinct places embed as commuting subgroups of the adelic
cover. The image of each local principal-series intertwiner carries the
irreducible admissible representation used in the semilocal tensor product.
This module relates their actions to the tensor evaluation and Whittaker
coefficient of the exceptional residue space. The setting is that of
Kazhdan–Patterson, *Metaplectic forms*, §II.2, pp. 123–126.

## Tensor actions

`kpFinitePlaceAdelicEmbedding_commute` uses the trivial coordinate of the
image of a distinct place and the commutation lemma for restricted product
cocycles. This gives `commuting_kpFinitePlaceRightTranslation`. On the source of
evaluation, `kpRealizationTensorRep_eq_slotRep` identifies the action of the
local cover with `TensorIsotypy.slotRep` on the corresponding factor.

`KPFinitePlaceRealization.isIrreducible_rep` applies
`isIrreducible_kpFinitePlaceLocalImage_of_pos` to the given exceptional
realization. Admissibility follows by embedding the image in the target
principal series, which is admissible. Together these yield scalar
self-intertwiners by `admissibleSchur_scalarEndomorphism`. The lemma
`KPFinitePlaceRealization.le_iSup_factorIntertwiners` takes local right
translation isotypy and expresses its spanning conclusion in terms of
`TensorIsotypy.factorIntertwiners`.

## Whittaker character and coefficient

For a nontrivial continuous unitary additive character \(\Psi\) trivial on
\(K\), `kpFiniteLocalAdditiveCharacter` is its restriction to the completion at
\(v\). The definition uses `finiteAdditiveRestriction_ne_one` and the continuous
equivalence between the finite completion models. The application lemma
identifies it with evaluating \(\Psi\) on the adele supported at \(v\).

Let \(T\) map the finite tensor product into continuous, rationally left
invariant functions on the adelic cover and intertwine each local action with
right translation. For \(e\) with trivial coordinate at \(v\),
`borelWhittakerCoefficient_kpRealizationTensorRep` shows that replacing \(y\)
by \(x y\), for \(x\) in the lifted local upper unipotent, multiplies the
coefficient of \(T y\) at \(e\) by the character
`kpWhittakerCharacter` for `kpFiniteLocalAdditiveCharacter Ψ hdiag v`.

The proof uses the continuous lift to write both coefficients as integrals over
the upper unipotent fundamental domain. Equivariance of \(T\) moves the action
to right translation of the argument \(e\), where the local lift commutes
with \(e\). Uniqueness of the lifted unipotent identifies that lift with the
adelic lift of the unipotent supported at \(v\). Its simple-root character is
the corresponding local character. Right translation of the integration
variable preserves the measure and carries the domain to another fundamental
domain. Rational left invariance of the integrand then gives the claimed factor.
