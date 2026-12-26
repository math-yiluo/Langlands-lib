# Weighted characters in the source height coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.6, pp. 197–198, use a map from compact tests of the
ambient space $\tilde X$ to almost compact invariant classes on a Levi
space $\tilde Y$. The map occurs inside the sum over proper Levis.
`Twisted.chart` in [TwistedRows](../TwistedRows.md) uses the normalized
orbital forms of `sourceChart`,
including the character, discriminant and Haar frame of the source.
Its index set consists of regular rational points.

`SpectralFrame` chooses additive coordinates $e$ from the image of
the twisted logarithmic height onto the standard integer lattice
$\Lambda\subset\mathbb R^n$. The rational base point of $\tilde Y$
has coordinate zero. For a Levi embedding with base point image $z$,
the ambient height of $x\in\Lambda$ is

$$
 p(x)=H_{\mathrm{lin}}(e^{-1}x)+\tilde H_X(z).
$$

Here `leviHeightLinear` restricts invariant rational characters.
`LeviSpectrum.projection` uses the full affine map `leviHeight`.
Changing the Levi coordinates leaves compact orbital forms unchanged.

The characterization is Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §6.4, pp. 132–134, especially the
proposition on p. 134. Let $q_y$ be the compact invariant class of
the slice at height $y$ of the almost compact class $q$. With
$x=e(y)$, `LeviSpectrum.Matches f q` requires

$$
\int e^{-\langle\mu,x\rangle}\operatorname{tr}(\pi_{i,\mu},q_y)\,d\sigma(\mu)
=\int e^{-\langle\mu,x\rangle}J^{\tilde X}_{\tilde Y}(\pi_{i,\mu},f)\,d\sigma(\mu)
$$

for every index $i$ of the tempered model and every $y$. The pairing
in the exponent uses the imaginary parameter. Both integrals use the
same probability Haar measure on the imaginary torus, absorbing the
inverse volume of the torus. `LeviSpectrum.phi` selects the linear
map characterized by this equivalence when its existence is known.

`Conditions` spells out the inputs to `WeightedPadic.PaleyWienerRealization`
and `WeightedPadic.Phi`. They are regularity, finite support and fixed
vector control at each level, twisted Paley–Wiener, descent series on
the induced orbits, and the two coefficient support laws of §6.4
(4), (6), pp. 132–134. See also §§6.1–6.2, pp. 128–130, and §6.4
(7)–(9), pp. 134–136. The weighted **character** in this model and
the geometric weighted orbital integral in the invariant recursion
have different domains.
