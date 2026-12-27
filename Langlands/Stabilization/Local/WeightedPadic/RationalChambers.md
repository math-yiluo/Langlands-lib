# Chamber coordinates and imaginary shifts

`RationalChambersStatement` is a coordinate form of the simultaneous
choices for the twisted parabolics in Waldspurger, *La formule des traces
locale tordue*, arXiv:1205.1100v2, §§2.1–2.3, pp. 31–33. The shifts are
used in §§2.6–2.7, pp. 38–39. This file states the existence of such
coordinates and the phase formula for arbitrary coordinates satisfying
the specified conditions.

## The simultaneous choices

Let `L` describe a twisted Levi and a parabolic over a nonarchimedean
local field of characteristic zero, and let \(e\) carry the twisted
Levi height image isomorphically to a full lattice \(\Lambda\subset E\).
The first conclusion gives a finite Euclidean space, a root set \(R\)
in it, a Levi flat \(a\) and a `RationalChambers L e R a` system.
The root set describes chamber geometry in the sense of `GMFamily`.
The flat models \(\mathcal A_{\tilde M}\), its subspace `centralSpace R`
models \(\mathcal A_{\tilde G}\), and the relative space is the
orthogonal complement of the latter in \(a\). The Euclidean structure
specifies the volume convention on that relative space.

The system uses `TraceFormula.Local.ArthurHeights`. In particular it
has charts indexed by all chambers of \(a\) with a common maximal compact
open subgroup, Iwasawa factorizations and projected heights. Adjacent
heights differ along the indicated wall normal with the prescribed sign.
The charts cover the rational parabolics presented by `LeviCoordinates`
with the same rational embeddings. Here the untwisted scheme inclusion
and the twisted embedding agree with the original ones. The base chamber
retains the original radical. The compact subgroup may be chosen anew
to work simultaneously for all the parabolics. Each chart carries
`SourceRestriction` for the original ambient and Levi measures and
characters, so `chart` yields a `SourceLevi` in every chamber.

The linear identification \(D:E\to a\) sends the height of \(m\) in
lattice coordinates to a vector whose relative projection equals the
projection of the ordinary logarithmic height supplied by `ArthurHeights`.
For \(x\in\Lambda\), \(D(x)\) is relative exactly when the linear ambient
height of \(e^{-1}x\) vanishes. These conditions express the projection
of §2.1 on the lattice and on realized heights.

## Identifying a chamber

Distinct chambers have distinct radicals. Each chamber contains the
height \(h=D(e(H_{\tilde M}(m)))\) of a central rational point \(m\)
fixed by the Levi twist. For **every** such point of regular height,
the radical of the chamber with positive set `posSet R h` is exactly
\[
 \{u\in G(F) \mid i(m)^{-n}u\,i(m)^n\longrightarrow 1
                       \text{ as } n\to\infty\}.
\]
This is the contracting subgroup description of the parabolic attached
to a direction in the fixed split center. It records how the indexing
by restricted root signs in §2.2 acts on the actual group. With the
height convention \(\log|\chi(m)|_F\), a positive root gives an
expanding eigenvalue for conjugation by \(i(m)\), hence contraction for
conjugation by its inverse. The presence of a central height in each
chamber reflects the full lattice of the fixed split center and the
openness of the chambers.

## Imaginary variable

For a real continuous linear functional \(\ell\) on \(a\), `shift`
is the class of \(\ell\circ D\) modulo the periods of \(\Lambda\).
The second conclusion gives continuity in the norm topology on the
dual of \(a\), with the pointwise quotient topology on `RealTorus`,
and the identity
\[
 \operatorname{phase}(x,s+\operatorname{shift}(\ell))
 =\operatorname{phase}(x,s)\exp(i\ell(D(x))).
\]
This uses the full lattice and the representative formula of
`SpectralMeasure`. In particular it fixes the scale of the auxiliary
variable in the shifts by \(\ell\) and by \(\ell/2\) of §2.7.
