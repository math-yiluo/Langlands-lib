# Normalized orbital forms on real and complex points

This module compares the forms of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.4, pp. 34–35 with the full-stabilizer
coordinates of [archimedean one-datum transfer](../Transfer/Archimedean.md).
The base field is `RCLike` and smoothness is real smoothness in a rational
chart. The indices `Regular` carry the strong regularity conditions of
[Source](../SimultaneousTransfer/Source.md). The normalizing determinant
is that of $1-\operatorname{Ad}(p)d\alpha$ on the quotient by its kernel,
using the actual differential and $|a|_F=\|a\|^{[F:\mathbb R]}$.

## The invariant form

Let $Z_p$ be the full rational stabilizer and $H_p$ the rational points of
its algebraic identity component. `Neutral` augments `SourceData` with the
regular centralizer models, the neutral measures and their compatibility with
the full measures via counting measure on $H_p\backslash Z_p$. Write $k_p$
for the cardinal of this finite nonempty set and $D_p$ for the absolute
moving determinant. `source` is the complex linear form

$$ I_p(f)=\sqrt{D_p}\,k_p\,O_p^{\rm full}(f). $$

`targetRoot` from [ArchimedeanMatching](../Transfer/ArchimedeanMatching.md)
is used here on the **source** group because it computes the entire square
root, without removing any moving torus. The restriction of a test to the
orbit is weighted by $\omega(x)$ and set to zero if the character is
nontrivial on the integration subgroup. Linearity follows by evaluating on
coset representatives and using absolute integrability. `orbital_zero`
shows vanishing for any test zero on the orbit.

`source_neutral` proves that $I_p$ equals $\sqrt{D_p}$ times the corresponding
weighted integral on $H_p\backslash G(F)$. The proof applies
[centralizerIndex](../SimultaneousTransfer/CentralizerIndex.md), using
continuity of the rational twist and commutativity of the regular centralizer.
The formula includes character cancellation when $\omega$ is trivial on
$H_p$ but nontrivial on $Z_p$. `inv_index_source` gives the form entering
the matching sum with the inverse index.

## The auxiliary forms

`aux_eq` identifies the auxiliary tests from [ArchTest](ArchTest.md) with
those of one-datum transfer. The compact bound on the nonzero set extends
to its closure by continuity of the projection and Hausdorffness downstairs.
The converse uses inclusion in the closed support. The two expressions for
the inverse character agree by taking values in $\mathbb C$.

`individual` multiplies the full-stabilizer integral **upstairs** with trivial
orbital character by the square root of the determinant **downstairs** at
the projected point. `stable` sums over a supplied transversal of rational
orbits in the upstairs geometric class. `stable_apply` factors out the
upstairs square root at the index if it equals the downstairs square root
at all representatives. This is a comparison in the given upstairs quotient
measures. Identifying these measures with measures on the downstairs orbit
and proving the discriminant hypothesis are separate geometric steps.

Both constructions take absolute integrability as input. `source_converges`
and `stable_converges` obtain these inputs from `Transfer.Archimedean.OrbitalStatement`
for the indicated finite-dimensional Lie group structures.
