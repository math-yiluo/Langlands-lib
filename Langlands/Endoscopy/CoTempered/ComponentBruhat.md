# Bruhat ordering of the fixed Weyl cells

`FixedWeyl.Bruhat` specifies group representatives $r(w)$ with value $1$
at the longest representative. For the opposite inducing subgroup $O$ and
standard parabolic $P_s$, the **inverses** of these representatives must
parametrize $O\backslash G/P_s$ bijectively on minimal representatives.
Here $G$ denotes the identity subgroup of the full group. The outside
automorphism must send $r(w)^{-1}$ to a left $O$-multiple of
$r(\theta w)^{-1}$.

`translated_bijective` transports a bijection of double cosets through a
group isomorphism $f$ and a conjugation of the left subgroup by $m$. The
new group representatives are $f(r(w)m^{-1})$. The proof checks the
double coset relation in both directions and lifts each class using
$m^{-1}f^{-1}(x)$.

On a stable face, `Diagram.minimal` shows that $\theta w$ is still
minimal. Injectivity of the Bruhat parametrization now identifies fixed
double cosets with fixed Weyl representatives in `Bruhat.fixed_iff`.
`Bruhat.cover` takes an ordering of the finitely many closed-subgroup
double cosets with open initial unions, replaces its representatives by
the specified ones, and restricts the resulting bijection to the fixed
indices. This proves `Cover` assuming the local `CellData.AtFace`
conditions and representative equalities on the nonlongest fixed cells.

This is an internal step in the component trace argument for AGIKMS,
Appendix B. It uses `Geometric.closedSubgroupOrbitOrdering` and
`Geometric.OrderedDoubleCosets.classifiedRepresentatives`.
