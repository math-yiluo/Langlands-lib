# A parameter on one sheet over a marked modification

Suppose a modification square on $Y$ has a mark $z:\operatorname{Spec} k
\hookrightarrow Y$ with lift $d$ to the étale piece $D$, equation $t$
and overlap unit $u$ as in `MarkedModification`. Let $p:X\to Y$ be
separated, and let $l:D\to X$ lift the structure map of $D$. Assume the
graph $a:D\to D\times_Y X$ is open. This holds when the projection to
$D$ is étale by `sheet_open`. The graph is closed by separatedness.

For any `UnitRestriction p J`, `MarkedModification.exists_pointParameter`
gives a section of $J$ on the overlap $K$ satisfying `IsPointParameter`.
Its corresponding unit on $K\times_Y X$ restricts to $u$ on the graph of
the restricted lift and to $1$ on every test disjoint from that graph.

The condition `ExtendsByOne` on functions expresses these two restrictions.
The proof glues the pullback of $t$ and the constant $1$ on complementary
opens. Extension by one commutes with pullback, and it preserves units by
the basic open criterion. If a test kills the glued function, its image
lies in the chosen open, as seen by testing on residue fields. It then
factors through that open and kills $t$. Thus the function cuts out the
composite of $d$ with the graph, scheme-theoretically. `CutsOut.ker_eq`
identifies the resulting ideal by testing the equation on the closed
immersion and on the zero subscheme of the function.

The mark upstairs is $l\circ d$. It is a closed immersion from the spectrum
of a field and its ideal becomes the unit ideal over the open piece.
Cancellation of pullback squares shows that over $D$ this ideal cuts out
exactly $a\circ d$. Restricting the glued function to the overlap and using
the unit comparison therefore gives the asserted section. This supplies
the one-point condition of `InducedModification` for the marked
cocharacter calculation of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Propositions 4.10.3 and 5.5.1, given the indicated lift.
