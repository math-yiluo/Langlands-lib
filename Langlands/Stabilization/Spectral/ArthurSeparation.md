# Ordinary separation with Arthur's operator order

`ArthurSeparationStatement` compares the ordinary case of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1205–1206, to the grouped selected component of Arthur,
*The Endoscopic Classification of Representations*, §3.1, p. 124,
(3.1.1)–(3.1.2), for trivial characters.

Fix a regular pair $(M,w)$ and use the transported parabolic $Q=wP$ as
Arthur's base for this term. Thus the other parabolic $w^{-1}Q$ is $P$.
Write $T$ for the transfer from $P$ to $Q$ and $M_0=M_{P|Q}(0)$ for the
unitary standard map back. At the ordinary origin the point in the
transfer formula is $w^{-1}g$, using the chosen representative. For a
restricted test on the norm-one fibre, `ProperFamily.arthurOp` compresses
$$
  T M_0\,\rho_Q(f)
$$
to the space selected on $Q$ by the infinitesimal and away Hecke
characters. It is trace class with the same trace as the compression of
$\rho_P(f) M_0 T$ to the corresponding selection on $P$ in `fibreOp`.
The comparison chooses the base separately for each regular pair.

`arthurSum` multiplies each of these traces by the size of the rational
Levi orbit and the semistandard weight `arthurWeight`. The latter is
$|W_0^M|\,|W_0^G|^{-1}$ times the inverse absolute determinant on the
quotient by the full central heights. This sum equals `orbitSum`.
At each label the MW coefficient satisfies `DiscreteTermSeparation`
with `arthurSum` and the canonical ordinary action on the norm-one
slice. The absolute radius sum uses the same initial family throughout.

The assertion assumes `LeviHeightActionStatement` and
`LeviWeylCountStatement`. It uses `inducedRealization`, `inducedTransfer`
and `standardTerms` for the remaining proper inputs. Other data include
a `ProperFamily` with finite index types, height coordinates, Cartan
frame, matching level and `CountedDiscreteSpectrum` on the canonical
and induced representations. It is a component comparison for a given
set of pairs. It does not establish spectral exhaustion or construct
these counted spectra.
