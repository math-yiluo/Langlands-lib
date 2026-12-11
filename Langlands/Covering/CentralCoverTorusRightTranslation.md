# Right translation of smooth torus sections

`coverSmoothTorusRightTranslation` takes a smooth torus section \(\phi\)
and proves that \(e\mapsto a\phi(eb)\), for a covering point \(b\) and a
complex scalar \(a\), is a smooth torus section for any Iwasawa compact
of the same parabolic. The inducing subgroup must project into the
adelic parabolic. `IsCoverTorusInducingCharacter.le_parabolicRange`
verifies this for the torus inducing characters.

Associativity preserves left invariance. Since Iwasawa heights agree on
the adelic parabolic by `IsIwasawaCompact.height_map`, the half-modulus in
the character law is independent of the compact there. Smoothness and
center finiteness of the right translate use `IsSmoothFunction.rightTranslate`
and `IsCenterFinite.rightTranslate`. Multiplying its archimedean slices by
\(a\) preserves the annihilation equations by linearity. Submultiplicativity
of the representation height bounds the norm after translation. The proof
uses the inverse translation for a negative exponent and treats the
zero-dimensional representation by constancy of its norm.

`IsInfiniteSubgroupFinite.rightTranslate_conjInv` proves compact finiteness
of \(e\mapsto\phi(eb^{-1})\) at \(\pi(b)^{-1}K\pi(b)\) from compact
finiteness of \(\phi\) at \(K\). Conjugation by \(b\) sends the covering
preimage of the new infinite compact into that of the original compact.
The new orbit span lies in the linear image of the original finite-dimensional
orbit span under right translation by \(b^{-1}\).
