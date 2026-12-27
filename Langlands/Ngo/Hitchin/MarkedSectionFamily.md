# Sections with prescribed value at a mark

This is a derived step toward the rigidification of the Picard stack in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7, pp. 62–63. It uses the marked test functor $L$ of
`MarkedTests`, whose marks $m_T:T\to L(T)$ commute with change of test.
The intended example takes $L(T)$ to be the curve over $T$.

For a framed torsor $P$ on $L(U)$ and $t:T\to U$,
`HasFramedSection` means that a map $s:L(T)\to P$ above $L(t)$ satisfies
$s m_T=\mathrm{frame}_P\, t$. For the pulled-back group flat and locally
of finite presentation, `hasFramedSection_iff` identifies this with the
existence of a framed isomorphism from the unit to the restricted torsor.
The proof uses the point equivalence for pullback and
`FramedTorsor.unit_hom_iff`. An equivariant isomorphism out of a trivial
torsor gives a section by evaluation at one, and a section gives an
isomorphism by translation. Both preserve the indicated marked values.

`SectionFamily` for a space $Q$ over $L(U)$ consists of a quasi-compact
map $p:Y\to U$ with a section over $L(Y)$ such that every section on
any test over $U$ is its pullback along some map to $Y$ over $U$. A
parameter need not be unique. The existence of such a family is an input.

If the underlying space of $P$ is separated over $L(U)$, then
`SectionFamily.framed` cuts this family down by a closed equalizer. The
two maps are the section evaluated at $m_Y$ and the frame pulled back
along $p$, considered over $L(U)$. A test map to $U$ lifts to the
equalizer precisely when it admits a framed section. If a monomorphism
$Z\to U$ has the same lifting condition, it is a retract over $U$ of the
equalizer by applying the two criteria to the parameter maps themselves.
In `SectionFamily.quasiCompact`, preimages of compact opens in $Z$ are
therefore continuous images of compact sets. This proves quasi-compactness
of $Z\to U$.
