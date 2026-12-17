# Specialization of the affine dimension

`Langlands.Ngo.Support.affineDimensionSpecialization` proves
[`AffineDimensionSpecializationStatement`](AffineDimensionSpecialization.md).
Let $P$ be a smooth commutative group of relative dimension $d$ over $S$,
with the given étale-local polarized Tate fibre realizations. If $s$
specializes to $t$, the affine dimensions satisfy $\delta_s\leq\delta_t$.
The key comparison goes in the opposite direction on abelian quotients.

## Comparing two fibres on one neighbourhood

First work on a neighbourhood $T$ with Noetherian underlying space. Let
$H$ be the relative identity component of $P_T$ carrying the realizations.
In `compare_on_component`, the open immersion $H\to P_T$ gives smoothness
of relative dimension $d$ over $T$. Smoothness of $P_T$ supplies a
geometrically connected relative identity component. Uniqueness of the
component transfers geometric connectedness to $H$. By
[`affineDimensionAt`](../../AbelianScheme/AffineDimensionAtProof.md), we
can compute each affine dimension of $P_T$ on the corresponding geometric
fibre of this same $H$.

Suppose $s'\in T$ specializes to $t'\in T$. Write $F_x(M)$ for the geometric
fibre of the given coefficient module at $x$ and $B_x$ for the form there.
In `compare_on_chart`,
[`condensedQbarSpecialization`](../../AlgebraicGeometry/CondensedQbarSpecializationProof.md)
provides a linear map $\alpha:F_{t'}(M)\to F_{s'}(M)$ transporting germs.
Since the forms arise from one alternating coefficient pairing,
[`condensedQbarPairing`](../../AlgebraicGeometry/CondensedQbarPairingProof.md)
gives
\[
 B_{s'}(\alpha v,\alpha w)=B_{t'}(v,w).
\]

Let $e_x:V_\ell(H_{\bar x})\simeq F_x(M)$ be the supplied identifications
of the rational Tate spaces over $\overline{\mathbf Q}_\ell$. Then
$\sigma=e_{s'}^{-1}\alpha e_{t'}$ preserves the pulled-back polarizations.
`compare_realizations` applies the dimension inequality of
[`geometricTateSpecialization`](GeometricTateSpecializationProof.md) to
$\sigma$. Indeed, if $A_x$ is the abelian Chevalley quotient, lifting
$V_\ell(A_{t'})$ by a linear section, applying $\sigma$ and projecting to
$V_\ell(A_{s'})$ preserves the nondegenerate quotient pairing. The composite
is injective. Thus
\[
 2(d-\delta_{t'})=2\dim A_{t'}\leq 2\dim A_{s'}=2(d-\delta_{s'}),
\]
which gives $\delta_{s'}\leq\delta_{t'}$.

## Descent and the minimum criterion

`affineDimensionSpecializes_of_local_polarizations` chooses $T\to S$ at
the special point $t$, with a lift $t'$. Since the map is étale it is flat,
so `Flat.generalizingMap` lifts $s$ to a generalization $s'$ of $t'$.
The base change formula in `affineDimensionAt` identifies the values at
$s',t'$ with those at $s,t$, proving the inequality on $S$.

The last clause of [`deltaRegularity`](DeltaRegularityProof.md) now applies.
A generic point of $Z$ specializes to every point of $Z$, so its affine
dimension is the minimum $\delta_Z$. Under δ-regularity the pointwise bound
$\delta_x\leq\operatorname{coheight}(x)$ gives
$\delta_Z\leq\operatorname{codim}_S Z$ by taking the infimum over $x\in Z$.
Conversely, applying the minimum bound on irreducible closed sets to
$Z=\overline{\{x\}}$ recovers the pointwise bound for each $x$. This
argument uses sets of scheme points and requires no constructibility of the
strata.

The polarization and the two formulations of δ-regularity come from Ngô
Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §§7.1.4–7.1.6, pp. 111–112. The dimension comparison uses
the injectivity argument of Lemma 7.7.5, p. 130. The local coefficient
modules and the fibre identifications are hypotheses here.
The source is `ngo-2010-fundamental-lemma-published`
(SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
