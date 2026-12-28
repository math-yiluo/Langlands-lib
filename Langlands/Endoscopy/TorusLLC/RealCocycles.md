# Continuous cocycles on the real Weil group

Let \(M\) be an abelian group with an integral representation \(\rho\) of
the absolute Galois group of \(\mathbb R\). Write \(\sigma\) for the image
of \(j\) under `MW.realWeilProjection`, and \(D\) for `AnalyticDual ρ`.
The action on \(D\) evaluates a character on \(\rho(\sigma)^{-1}m\).
Since \(\sigma^2=1\), this equals evaluation on \(\rho(\sigma)m\).

`realRestriction` sends a continuous cocycle \(z\) to the continuous
homomorphism \(b(u)=z(u)\) on \(\mathbb C^\times\). Set \(d=z(j)\).
The relations in `Langlands.Weil.Archimedean` give

\[
 b(\bar u)=\sigma b(u),\qquad b(-1)=d\,\sigma d,\qquad z(uj)=b(u)d .
\]

Here the first identity follows from \(ju=\bar u j\) by cancellation,
and the second from \(j^2=-1\). Conversely `realCocycle` constructs \(z\)
from \(b,d\) satisfying the first two identities. Its formula is continuous
on the product of complex units with the discrete parity space. The proof
checks the cocycle identity on the four pairs of components.

`realBounded_iff` reduces compact containment of the image to compact
containment of the restriction. A compact set containing the latter,
united with its translate by \(d\), contains the full image.

## Detecting equality modulo coboundaries

`real_class_eq_iff` says two cocycles differ by a coboundary exactly when
their restrictions agree and the characters \(z(j),z'(j)\) agree on
\(M^\sigma\). A coboundary has both properties by evaluation. Conversely
the ratio \(z'(j)/z(j)\) kills the kernel of \(1-\rho(\sigma)\).
`factor_complex_character` passes to the quotient by that kernel and
applies `Langlands.Topology.exists_complex_character_extension` along
the injection into \(M\). The extended character \(a\) gives
\(z'(j)/z(j)=a\,\sigma(a^{-1})\). Evaluation on both components now gives
the coboundary identity on the entire Weil group.

These results are direct consequences of the real Weil group relations,
the cocycle definition in `Langlands.Endoscopy.Cover.Torus`, and divisibility
of the complex units. They require no finiteness hypothesis on \(M\).
