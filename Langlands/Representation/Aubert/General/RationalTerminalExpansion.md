# Assembly from the terminal summands

In `Langlands.Aubert.General.RationalPointFamily`, `rationalCellDiagram`
is `Complex.signedQuotients` of the standard rational family, with terms
indexed by removed subsets. Write $A$ for this diagram, $j$ for the
finite-length rank $t$ inclusion, $d=r-t$ for the number of roots to be
removed and $F=A.\mathrm{quotient}(d)$. Take $t<r$.

`IsTerminalExpansion` tests a map $f_X:A^d(FX)\to X$ on each inclusion
$\iota_s$ for $|s|=d$. With $I=s^c$ retained, the condition is

$$
q_I(f_X\circ\iota_s)\circ v_{p_I FX}\circ \tau_X=w_I\,1_{q_I X}.
$$

Here the two Jacquet functors, unit and terminal cell are those of
`IsTerminalCellMate` in `General.RationalTerminalCell`, at the cocharacter
`standardCocharacterForDuality` for $I$. The test is for **every** lift
of the corresponding longest representative.

`RationalTerminalExpansionStatement` asserts that for every family of
nonzero complex weights on retained subsets one can choose these maps
naturally on $j$, with each $f_X$ an epimorphism. This internal formulation
uses the summand inclusions of `General.ComplexSignedQuotients`. Its
epimorphism condition is motivated by the displayed equation, which gives
a right inverse up to a nonzero scalar after each $q_I$. No condition on
the incoming differential is imposed here.
