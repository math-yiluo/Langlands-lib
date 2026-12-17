# The strong generic member property at a fixed Whittaker datum

AGIKMS, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, Appendix D.1, p. 180, Conjecture D.1.1, assumes
the packet and its pairing have been constructed. Fix a representative
`w` of a Whittaker datum, a tempered parameter, and a finite model
$S$ of its component group as in [Parameter](Parameter.md).

`PacketPairing` attaches to every member $a$ a finite-dimensional
irreducible complex representation $\rho_a$ of $S$. Equivalent
representations must label the same member. `value` is the character
$s\mapsto\operatorname{tr}(\rho_a(s))$. This allows a nonabelian
component group and does not require the labeling to exhaust its
irreducible representations.

At a nonarchimedean place `SmoothPacket w C` includes a finite nonempty
family of pairwise inequivalent irreducible admissible smooth
representations and the pairing for `w`. `SmoothConjecture w Q` says
that there is a member $a$ with a nonzero $(U,\chi)$-equivariant linear
form, that every member admitting such a form equals $a$, and that
$\operatorname{tr}(\rho_a(s))=1$ for all $s\in S$. Here $U$ and $\chi$
are `w.U` and `w.χ`. This uses the functional space on the actual
representations, as in [Strong](Strong.md).

At an archimedean place `ContinuousConjecture` uses the supplied
topologized smooth globalizations and requires the nonzero form to be
continuous. The indexing by the members of the packet and the choice
of the globalizations are external to this predicate.

The predicates permit the Weil group as a parameter. For D.1 take
`FiniteParameter F`, `RealParameter` or `ComplexParameter` with the
corresponding field and point model. The identification of the L-group
with that of the rational group, the construction of the packet, and
the choice of its correspondence for `w` are inputs. No correspondence
or general existence theorem for a generic member is asserted here.
