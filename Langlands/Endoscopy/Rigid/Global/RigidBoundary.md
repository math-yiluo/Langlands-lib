# Central boundary and rigid lifting

This module compares the two rows following (3.18) of T. Kaletha,
*Global rigid inner forms* (2018), §3.6. Let $E$ be a profinite global
extension with band $P$ and take a central quotient of discrete
coefficient groups $1\to A\xrightarrow{i}G\xrightarrow{q}Q\to 1$.
Write $Z=i(A)$. The intended quotient is $G/Z$ on geometric points.

`centralEquiv` identifies invariant band homomorphisms into $Z$ with
those into $A$. The lift $\phi_A$ of $\phi:P\to Z$ through $i$ is
locally constant by injectivity, which also gives multiplicativity
and equivariance. `theta` takes $\phi$ to $(\phi_A)_*[E]$. For the
extension with the prescribed finite projections this is the evaluation
description of $\Theta^P_{\dot V}$ in §3.3 following (3.10). When $G$ is abelian,
`map_theta` gives the right square by applying $i$ to a representative
of this class. The result is transgression into $G$.

For any quotient class $x$ and invariant homomorphism $\phi$, the
criterion `exists_rigid_iff` is
$$
\exists y\in H^1(P\to E,Z\to G),\quad q_*y=x,\quad y|_P=\phi
\qquad\Longleftrightarrow\qquad
\partial x=(\phi_A)_*[E].
$$
In the forward direction evaluate a representative of $y$ on a
continuous normalized section. This lifts a cocycle for $x$ and has
central defect given by applying $\phi_A$ to the section's factor set.
This proves the middle square `boundary_toQuotientH1`. Conversely, if
the classes agree, `boundary_eq_iff` provides a lift with precisely that
defect. The lift is then a splitting in the sense of `SectionSplitting`.
The corresponding rigid cocycle restricts to $\phi$ and recovers the
lift by section evaluation, so it maps to $x$.

Consequently the image in quotient cohomology is the preimage of the
range of `theta` under the boundary map. In particular,
`toQuotientH1_surjective` gives surjectivity provided evaluation in the
abstract kernel $A$ is surjective. The arithmetic surjectivity of this
evaluation for the distinguished finite projections is a separate input.
