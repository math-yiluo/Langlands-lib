# Transfer columns with a fixed descendant basis

This construction relates the rational component sum of James Arthur,
*A stable trace formula II. Global descent formulas*, (2.8), p. 25, to
the transfer entries in §6, (6.6)–(6.9), pp. 79–82. It keeps the
ordinary descendant basis fixed, so that the unipotent terms of
*A stable trace formula I. General expansions*, (7.3), p. 94, can be
read in the same coordinates.

For a measured presentation $X$, `Adapted` consists of an ambient
basis, transport from the given descendant basis, and a proof that
the transported ordinary vectors are unchanged and form the indicated
ambient block. When the quotient has simply connected derived group,
the local rational component group is trivial. In `adapted`, inner
closure then gives compatibility. The test span and the scale of
each measured line give `OrbitalLines` since each component ratio is
one. The forward implication of `orbitalLines_iff` installs the block
in a new ambient basis. Rescaling the germ transport in this construction
preserves its ordinary vectors.

For a line with unipotent index $b$ and scale $z$ at an ambient label
$e$, `Adapted.label` adjoins $b$ in the installed block. The resulting
label has the semisimple class of the bounded representative and its
invariant distribution is $z$ times that at $e$. Hence admissibility
passes from $e$ when the semisimple classes agree. `Adapted.column`
uses $b$ as its ordinary coordinate. For a descendant test transfer
$P$ and stable index $u$, `Adapted.entry` applies `Line.evaluate` to
the row of the image of $u$, obtaining

$$
  X.\mathrm{atLabel}(e,\mathrm{row}(P(u))) = z\,P_{u,b}.
$$

When the original ambient block already carries the transported basis,
`innerSlice` uses the given membership in a resolved system and reindexes
the bounded representative by equality of the underlying rational
classes. `innerLine` takes the coordinate of `Column.ofInner`. The Jordan
identity for that slice gives scale one, so `inner_entry` is evaluation
at the column coordinate for every function on the descendant basis.
