# Uniform compact bounds on regular twisted centralizer slices

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4, pp. 34–35, evaluate compactly supported tests on twisted
conjugates in the orbital integrals used for matching. The following
internal estimate controls the support as the regular point varies, for
the study of simultaneous transfer in I.4.11(i), pp. 95–96.

For an automorphism \(a\) of a group scheme over a field \(F\),
`PowerTorus a` specifies a torus over \(\bar F\), a morphism from it
to \(G_{\bar F}\), a positive integer \(k\) and a point \(s\) of
\(G(\bar F)\). Writing \(u\) for scalar extension, it requires
\[
u(a^k(x))=s\,u(x)\,s^{-1}\quad(x\in G(F)).
\]
Both \(s\) and all \(u(z)\) with \(a(z)=z\) must belong to the image
of the torus on geometric points.

For connected reductive \(G\), a twist \(\alpha\) of finite geometric
outer order and a `RegularModel` at \(p\), `powerTorus` constructs these
data for \(a=\operatorname{Int}(p)\alpha\). Take the invariant Borel pair
from semisimplicity and an inner power of \(a\) from `CentralizerTorus`.
`InvariantBorelDirection` gives a cocharacter fixed by \(a\) whose
centralizer is the torus of this pair. Iterating shows that conjugation
by \(s\) fixes the cocharacter, so \(s\) lies in that torus. The full
fixed subgroup remains represented and commutative after base change.
The direction's `fixed_le_torus` therefore puts the extended rational
fixed points in the same torus. Naturality of scalar extension identifies
the iterate on rational points with the geometric iterate.

Now suppose \(F\) is a characteristic-zero nonarchimedean local field
and the underlying scheme of \(G\) is affine and locally of finite type
over \(F\). For each compact \(C\subset G(F)\), `compact_regular` gives
a compact \(D\subset G(F)\) such that for all \(q\) sufficiently near
\(p\) with \(qp^{-1}\) in the full twisted centralizer of \(p\), and
all \(x\in G(F)\),
\[
x^{-1}q\alpha(x)\in C\quad\Longrightarrow\quad x^{-1}p\alpha(x)\in D.
\]
Use the spectral norm on \(\bar F\). The diagonal embedding construction
of `StableCompact` gives a closed matrix embedding diagonalizing the
torus image. Its composite with scalar extension is a closed embedding
since \(F\) is complete and embeds isometrically.
`PowerTorus.diagonalPower` gives the power identity and diagonal matrices
required by `TwistedCompact`, using the inverse torus point for \(s^{-1}\).
Finally, membership of \(qp^{-1}\) in the twisted centralizer says
exactly that \(a\) fixes it. Applying `DiagonalPower.compact_translate`
gives the asserted uniform bound.
