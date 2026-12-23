# Ordinary coefficients on a larger spectral domain

Arthur, *A stable trace formula I*, §3, pp. 39–40, (3.6), gives the ordinary
trace expansion. Section 7, pp. 97–100, uses a larger set of representations
in (7.9) and Global Theorem 2(a). The statement on p. 100 and the sum in
*A stable trace formula III*, §9, p. 131, both use the enlarged set, although
the last quantifier in the deduction on p. 132 prints the ordinary set.

`AtLabel` cuts the actual support of `aDisc` by the specified infinitesimal
character, with the central character and radius in `DiscreteSystem.Support`.
`Extension` requires an embedding of this support in an independent character
family with finite support on each test at this label. On the embedded indices
the values must be those of `AdelicDiscrete.character`, with the component Haar
measure and section of the central projection used by the ordinary trace. No
constraint that all the added characters be unitary enters the construction.

`ordinary` extends `aDisc` by zero. In `trace_test`, evaluating the selected
ordinary series on a single test leaves exactly one term on the image and no
terms off it. This gives the expansion over the enlarged family by
`CharacterCoordinates.expansion`. `endoscopic` evaluates the recursively
formed endoscopic slice on those same tests. The quasisplit identity follows
from subtraction. For arbitrary groups `eq_of_comparison` uses (9.1) of [III],
p. 129, at the specified label. Each single test comes from an extension by
outside units at some refinement containing any prescribed finite set of
places. Hence comparison at those levels identifies every coordinate, including
its vanishing outside the image. The converse `eq_iff_comparison` uses the
additional hypothesis that the endoscopic slice kills the common kernel.

This is a reduction for one infinitesimal character at one site. The lower
forms in the endoscopic slice come only from the decreasing recursion on
`Diagram.rank`. The identification of the enlarged characters with the
adelic domain on pp. 97–98, spectral transfer and the comparison itself are
separate inputs. In particular the coordinate evaluation alone does not
identify the coefficients with (7.9).
