# Generation of one coordinate of the simultaneous image

`PacketTable.Transfers.OrderedGradedImageStatement` connects the
[simultaneous image filtration](../SimultaneousTransfer/Filtration.md)
to the matrix criterion of [OrderedImage](OrderedImage.md).
The reference for the simultaneous image is Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.11(i)
and the start of I.4.12, pp. 95–96. The generation hypotheses below
are additional conditions on a chosen elliptic coordinate. They need
separate verification even when the simultaneous image theorem holds.

## Generation by leading terms

Fix a diagram $F$, layers $L$, one elliptic datum $e$, and a set $S$ of
classes in the stable quotient at $e$. Let $U$ denote the projection of
$F.\mathrm{projected}$ onto $e$. `Layers.GeneratedAt` means
$U\subseteq\operatorname{span}(S\cap U)$. The first assertion deduces
this inclusion from `TargetLeading` and `GradedGenerators`.

* At the bottom, the fixed stable cuspidal subspace at $e$ must be
  spanned by its intersection with $S$.
* For each $n$, `coordinates` reads the proper coordinates of degree $n$
  at representative Levis. Every tuple of fixed stable cuspidal classes
  there must lie in the span of these coordinates of simultaneous
  families which vanish in degrees above $n$ and take a value in $S$ at
  $e$. There is no prescribed value in the lower degrees.

The fixed stable cuspidal classes at $e$ extend by zero to simultaneous
families because all their relevant and irrelevant restrictions vanish.
For a simultaneous family with proper coordinates bounded by $n$,
`TargetLeading` places its degree $n$ tuple in the stated subspace.
Subtracting a combination of the indicated families removes that tuple.
The degree bound and the cuspidal bottom then give the inclusion in $U$
claimed above, without choosing a splitting of the filtration.

## Passage to ordered tests

`OrderedCuts.GridChart` specifies stable indices for every pair of
orbital parameters. The diagonal covers the strongly regular indices of
the given transfer rows at $e$. Values attained by supported packet
tests must be exactly those attained by the diagram's source rows on
this diagonal. Each connected product test must have a stable class
giving its whole matrix of values. The set `GridChart.pure` consists
of classes whose matrix is given by one pair of tests.

The second assertion assumes the nonarchimedean transfer and image
statement for the diagram, determination of the stable quotient by the
strongly regular rows at $e$, and `GeneratedAt` for `GridChart.pure`.
It concludes `GridSpan`. Indeed the transfer equation and determination
identify the stable class of a matched test with a member of $U$. Each
pure generator in $U$ gives a matrix $M$ whose diagonal is attained.
Its rank is at most one, so
$$
M(\delta,j)M(i,\delta)=M(i,j)M(\delta,\delta).
$$
The source rows are linear, hence the right side is attained as a
function of $\delta$. This gives the rectangular condition in the
matrix criterion.
