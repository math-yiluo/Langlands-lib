# Reducing middle truncation to orthogonality for a single sheaf

`Langlands.Geometry.Perverse.smoothReduction` proves
`SmoothReductionStatement`: `SmoothOrthogonalityStatement` implies
`MiddleTruncationStatement`. The orthogonality on smooth irreducible affines
stays a hypothesis throughout this module; the module
`Langlands.Geometry.Perverse.MiddleTruncationProof` proves it.

## Vanishing degree by degree

`homZeroByDegrees` works in the derived category of modules for a property
$P$ of modules closed under isomorphisms and containing zero. Suppose every
map from $A$ to a module of $P$ placed in a degree $q\ge m$ vanishes. Then
every map from $A$ to a complex $B$ in ordinary degrees $[m,m+r-1]$ with all
cohomology sheaves in $P$ vanishes. The proof is induction on $r$. For
$r=0$ the identity of $B$ is zero. In the inductive step, let $b=m+r-1$ be
the top degree. The ordinary truncation triangle
$\tau_{\le b-1}B\to B\to\tau_{\ge b}B\to$ has last term
$\mathcal H^b(B)[-b]$, which is in $P$ placed in degree $b$; so $f$ composed
to it vanishes, and $f$ factors through $\tau_{\le b-1}B$
(`Triangle.coyoneda_exact₂`), where the induction hypothesis applies.

## The cut on a lisse open

`shiftTest` translates the single-sheaf hypothesis
$$
\operatorname{Hom}(A',M[0])=0\quad\text{for locally free }M
\text{ and }A'\text{ in }\mathrm{le}(d-1)
$$
to all degrees: if $A$ is in `le ℓ X (m + d - 1)` and $q\ge m$, then
$A[q]$ is in `le ℓ X (d - 1)` (`le_mono`, `le_shift`) and shifting by $q$
sends $M[-q]$ to $M[0]$, so every map $A\to M[-q]$ vanishes.

`lisseCut` takes a noetherian scheme $X$ with $\dim X\le d$ on which the
single-sheaf hypothesis holds and a complex $K$ with locally free cohomology
sheaves, and builds a middle cut at $n$ from ordinary truncation. Put
$m=n-d+1$. The ordinary truncation triangle
$$
\tau_{\le n-d}K\to K\to\tau_{\ge m}K\to
$$
has bounded constructible terms (`ordinary_truncations`). Its first term is in
`le ℓ X n` by `le_of_ordinary`. For the last term, take a source $L$ in
`le ℓ X n`, that is `le ℓ X (m + d - 1)`. The zero module is locally free
on a noetherian scheme
(`isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace`), so
`homZeroByDegrees` applies with $P$ the locally free modules, the
cohomology sheaves of $\tau_{\ge m}K$ being those of $K$ in degrees at least
$m$. Hence every map $L\to\tau_{\ge m}K$ vanishes, which is
`ge ℓ X (n + 1)`.

## Generic cuts and gluing

`genericCut_of_smoothOrthogonality` derives `GenericCutStatement` from the
hypothesis. The base field is perfect in both cases of
`IsFiniteOrGeometric`: a finite field is perfect and an algebraic closure is
algebraically closed. On a nonempty reduced scheme of finite type,
`genericLissity` gives a nonempty irreducible affine open $U$, smooth of some
relative dimension $d$, on which $K$ has locally free cohomology. Then $U$ is
noetherian, $\dim U\le d$, and the hypothesis applies to $U$ with its
structure morphism, so `lisseCut` gives the cut on $U$. Finally
`genericReduction` turns generic cuts into `MiddleTruncationStatement` by
open–closed gluing and noetherian induction.
