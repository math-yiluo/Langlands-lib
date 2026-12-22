# Jordan decomposition of a compact endoscopic coordinate

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §1.4
(p. 107), defines compactness by compact closure of the cyclic group
and gives the commuting decomposition over algebraic extensions of the
local field. Sections 4.2 (p. 142) and 5.1 (p. 147) use the corresponding
factors on twisted spaces and on the endoscopic side.

`DiagramJordanStatement` concerns the target group of a `DiagramReference`
over a characteristic-zero nonarchimedean local field. On its points over
the separable closure use the affine point topology from the spectral
norm. The geometric coordinate \(\gamma\) satisfies the central twisting
equation `Z.RationalH` and has compact cyclic closure and commutative
full geometric centralizer.

The statement asks for \(\gamma=u\epsilon=\epsilon u\) with
\(u^{p^n}\to1\), \(u\) fixed by every Galois automorphism and
\(\epsilon\) of finite order prime to \(p\). Both factors must be unique.
The rationality clause on \(u\) uses the hypothesis `Z.tame` that each
cocycle value has order prime to \(p\). The commuting decomposition in
§1.4 alone does not state that clause. The centralizer hypothesis is
retained for `DiagramJordan` and the subsequent removal of \(u\) from
rational diagrams. This statement does not identify \(u\) with the
exponential of a Lie algebra element.
