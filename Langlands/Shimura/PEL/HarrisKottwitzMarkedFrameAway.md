# Recovering the away coordinate of a fixed point

`awayConjugatorOfLevel` takes a prime-local tuple, a level at the Hecke source,
and a rational marking to a virtual datum with an away comparison. The marking
respects the algebra action and the polarization up to a rational unit. A given
endomorphism intertwines with the virtual Frobenius and satisfies the translated
level equation. The result is a prime-to-$p$ group element $x$ satisfying
`HeckeFixedAt` and identifying the transported source level with the translate
of the comparison by right multiplication by $x^{-1}$.

This is the away part of the reverse construction for `MarkedFrame`.
`exists_marked_frame` in `HarrisKottwitzMarkedAwayLevelProof` at the identity
provides a frame on the source. By `FormIso.exists_precomp_eq` and the
similitude group identification, a representative of the given level differs
from it by precomposition. Taking the inverse of the corresponding group element
in the unopposite group gives $x$. Functoriality of the rational Tate map
transports the translated equation to the virtual datum. In its frame, Frobenius
acts by right multiplication by $\gamma$. The equation then compares the
translates by $\gamma^{-1}xg$ and $x$ at the target level. The coset criterion
`awayTranslate_eq_iff` gives precisely the required Hecke condition.
