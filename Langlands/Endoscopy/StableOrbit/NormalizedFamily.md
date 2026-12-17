# Constructing orbital families from a centralizer measure

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.1 (p. 14)
and §1.7 (p. 16), uses a geometric conjugacy class with a rational base
point and transports a single centralizer measure to the stabilizers of
the rational representatives. Here is the construction for a general
compatible action with commutative geometric stabilizer.

Write $G$ for the geometric group, $F=G^Γ$ for the fixed group, $x$ for
the fixed base point and $I$ for its stabilizer in $G$. Give $G$ a group
topology and $F$ the induced topology. In the application to local fields
this topology on geometric points is used for transport of measures.
The local constancy condition for Galois cocycles is separate.

`classTransporter` chooses an element $g$ taking $x$ to a point representing
a given rational class. `rationalClass_classTransporter` verifies that it
represents that class. The crucial fact for `rationalStabilizerTransport`
is that for $a∈I$ one has

\[
 σ(gag^{-1})=gσ(a)g^{-1}.
\]

Indeed, the transporter cocycle $g^{-1}σ(g)$ lies in $I$, hence commutes
with $σ(a)$. It follows by cancellation that $gag^{-1}$ is fixed precisely
when $a$ is fixed. Thus conjugation restricts to an isomorphism of the
stabilizers in $F$ at $x$ and at $gx$. Both maps are continuous by the
subspace topology. When $I$ is closed, the stabilizer in $F$ at $gx$ is
closed as the inverse image of $I$ under conjugation by $g^{-1}$.

For `normalizedFamily` assume $F$ is Hausdorff and locally compact, and
supply a topological group $T$ with a continuous group equivalence $e$
to the stabilizer in $F$ at $x$. Give $F$ and $T$ their Borel measurable
spaces and regular two-sided Haar measures $dg$ and $dt$. For each class,
compose $e$ with the conjugation isomorphism above and push forward $dt$.
The resulting regular two-sided Haar measure and $dg$ give a compatible
measure on the Borel left quotient by `QuotientIntegration.compatibleMeasureExists`.
The definition chooses such a measure for each class.

`normalizedFamily_isNormalized` verifies `IsNormalized` for this family,
using the embedding of $T$ into $I$ obtained from $e$ and `toIsotropy`.
This construction requires neither a finite class set nor a test function.
Finiteness enters when taking an orbital sum. The ambient normalization,
such as volume one on a specified compact open subgroup, belongs to the
choice of $dg$.
