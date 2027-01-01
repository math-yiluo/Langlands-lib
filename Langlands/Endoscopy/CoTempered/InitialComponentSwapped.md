# Dense comparison for a Levi with exchanged supports

`InitialComponentSwappedStatement` treats the generic induction comparison
in `InitialComponentInduction.Position` for one type of Levi coefficient.
It is an internal step toward the Jacquet and duality comparisons motivated
by AGIKMS, Lemma 7.2.2 and §7.3.

Let $L$ be a local group with open identity subgroup $K$ of index two,
with a chosen outside involution $\epsilon$. Both groups carry the indicated
nonarchimedean structures. Take parabolics $R,Q$ sharing a Levi $M$ that
contains $\epsilon$. Assume an `OppositeChart` in a rational realization of
$K$ over a nonarchimedean local field. This identifies the two restricted
parabolics with a standard one and its opposite, with compatible Levi and
radical coordinates. Write $H=K\cap M$, viewed inside $M$. Assume each
rational norm of the standard Levi, transported to $H$ by the chart, is
invariant under conjugation by $\epsilon$.

For a smooth coefficient $A$ on $M$, suppose an irreducible admissible
smooth $B$ on $H$ is given with a `SupportModel`. Thus there are $H$-maps
including $B$ into $A$ and retracting onto $B$. The resulting projector on
$A$ and its conjugate by $\epsilon$ sum to the identity. There is no
inequivalence requirement on the two summands.

Then `Generic R Q A` holds. For some family of continuous positive norms on
$M$, a dense set of the associated unramified twists of $A$ gives isomorphic
normalized inductions along $R$ and $Q$ in the full group. This conclusion
need not specify an isomorphism at the trivial twist.
