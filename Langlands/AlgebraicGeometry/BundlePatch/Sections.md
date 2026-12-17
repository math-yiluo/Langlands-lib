# Affine section tests for bundles

The tests connect the local bases in [`finiteLocallyFree`](../BundlePatch.md)
to the finite projective modules and scalar extension maps in
[the ring argument](Rings.md).

## Objects

A finite local basis gives finite presentation and hence
quasicoherence. For an affine open $V$ write $R=\Gamma(V,\mathcal O)$.
In `finite_projective_sections` pull the bundle back along the chart
$\operatorname{Spec}R\to S$. Pullback preserves finite local bases.
The pulled back sheaf is the tilde of its global sections by
quasicoherence. The finite locally free criteria from
`StacksFrontier.AlgebraicGeometry.FiniteLocallyFree` for tilde and for
modules make these global sections finitely presented and flat,
hence finite projective. The linear isomorphism on sections of the
affine chart transports the result to $\Gamma(V,M)$.

Conversely, `locallyFree_of_sections` concerns a quasicoherent sheaf
with finite projective sections on an affine open cover. On a chart
containing a given point, identify its sections with the global sections
of the restricted sheaf on the spectrum. Following
`Modules.FiniteProjectiveAffineLocalBases`, take a free neighborhood
there, compose its open immersion with the chart and transport the
trivialization to the open image. The finite basis may depend on the point.

## Maps

`iso_of_sections` tests a map between quasicoherent sheaves on an affine
open cover. Naturality of section pullback transports bijectivity to
global sections on the corresponding spectra. There, naturality of
`fromTildeΓ` exhibits the map as an isomorphism. The affine open
pullbacks jointly detect isomorphisms.

For a scheme map $f\colon T\to S$, an affine open $V$ in $S$ and an
affine $W\subseteq f^{-1}V$, `extendsLE` uses the tensor isomorphism
of `Modules.PullbackAffineSections` on a quasicoherent sheaf. Its
formula on $1\otimes m$ gives `Extends` for `sectionPullbackLE`.
For affine $f^{-1}V$ the case of equality gives `extendsApp` for
ordinary section pullback.
