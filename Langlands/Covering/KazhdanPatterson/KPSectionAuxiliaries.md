# Finite factors for a prescribed rational power orbit

`KPSectionAuxiliaries C v w x` records a pair of finite test families.
They match at every place, detect the rational orbit of $x$ on the linear
side, and agree with the unit pair almost everywhere. The factor at $w$
is a `KPSectionAuxiliaryPair`. Two finite sets $S,T$ control the projected
cover support by integrality off $S$ and the determinant power condition
on $T$. They satisfy `IsKPSectionPowerDetector n S T`, with $v$ in $S$
and $T$ disjoint from $S$.

`exists_kpSectionAuxiliaries` starts with a regular semisimple power
$x^n$ and an auxiliary pair at $w$ whose linear factor is nonzero at the
image of $x$. Choose $S$ to contain $v,w$ and all places where tameness or
integrality of $x$ fails. At the other places of $S$ use the detecting
tests from `exists_kpSectionFinitePair`. Choose the detecting places $T$
outside $S$. There, restrict the unit pair by `kpSectionDeterminantCut`,
which leaves the linear unit unchanged. At the remaining places use the
unit pair itself.

When $w\ne v$, `support` gives `KPSectionTensorSupport` for any tensor
agreeing with these factors at all finite places other than $v$. The lemma
`cut` allows an additional restriction at one place other than $w$ as
long as the cut contains the local image of $x^n$. The cut retains
matching and detection and can only shrink the projected support. These
properties allow class isolation after the determinant restrictions in
the proof of Theorem 19 of Flicker and Kazhdan, *Metaplectic correspondence*.
