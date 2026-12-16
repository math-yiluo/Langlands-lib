# Canonical transport of stabilizers

Let $G$ act on a separated $S$-scheme $Z$, and let $x,y:T\to Z$ be
two $T$-points. Write $I_x,I_y$ for the pullbacks to $T$ of the universal
stabilizer, with their inclusions $i_x,i_y$ into $G_T$.

In `Langlands.GroupScheme.ActionStabilizer`, `Carries` says that a section
$g$ of $G_T$ over $U\to T$ satisfies $gx_U=y_U$. Suppose $I_x$ is
commutative and such a section exists over a flat, surjective and
quasi-compact $U\to T$. `StabilizerDescentStatement` asserts that there
is a unique isomorphism $e:I_x\to I_y$ over $T$ with
`IsCanonicalTransport`. This condition requires the equality

$$
 (i_y\circ e)_V=\operatorname{Int}(h)\circ (i_x)_V
$$

for **every** $V\to T$ and every $h\in G_T(V)$ carrying $x_V$ to $y_V$.
In particular the characterization is independent of the choice of $U$
and $g$.

This is the comparison in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §2.1, pp. 29–30, in the generality of a scheme action. In the
regular centralizer application $y$ is the tautological point on the
regular locus and $x$ is the Kostant section at its characteristic.
Local conjugacy and commutativity of the source are hypotheses here.
