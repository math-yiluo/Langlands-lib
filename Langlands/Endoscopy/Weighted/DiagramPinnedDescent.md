# Descending the pinned isomorphism

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
p. 153, the comparison \(\bar\psi[y]\) of connected centralizers is
corrected by \(\operatorname{Int}(x)\) on the source. The corrected map
is defined over \(F\), and \(x\) belongs to the Levi. This module states
the descent step in terms of a dominant cocharacter defining the Levi.

Let \(K\) be an algebraic closure of a characteristic zero field \(F\).
Take affine group schemes \(D,E\) locally of finite type over \(F\), with
Galois pinning data \(p,q\) satisfying
[`DiagramRationalVectors`](DiagramRationalPinning.md). For an isomorphism
\(\psi:D_K\to E_K\), `DiagramInnerComparison` means that for each
\(\sigma\in\operatorname{Aut}(K/F)\) its pullback along
\(\operatorname{Spec}(\sigma)\) equals
\(\psi\circ\operatorname{Int}(z_\sigma)\) for some \(z_\sigma\in D(K)\).

`DiagramPinnedDescentStatement` asserts the existence of an isomorphism
of Galois pinning data over \(F\) and a `SplitPinning.Iso` over \(K\)
whose group and torus maps are its scalar extensions. The latter records
preservation of the simple root vectors. Its group map equals
\(\psi\circ\operatorname{Int}(x)\) for some \(x\in D(K)\).

Whenever \(\psi\) already carries a dominant cocharacter \(\nu\) of the
source torus to a dominant cocharacter \(\nu'\) of the target torus as
maps into the groups, this same \(x\) centralizes \(\nu\). Thus \(x\)
belongs to the geometric Levi \(Z_{D_K}(\nu)\), and the extended torus
map sends \(\nu\) to \(\nu'\). Only the corrected comparison is required
to descend. No rationality of \(x\) is asserted.
