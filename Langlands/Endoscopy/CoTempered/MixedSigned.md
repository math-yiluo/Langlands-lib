# The signed operator on the mixed GL extension

The proof of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Proposition 4.5.2, pp. 94–96, compares the action on the Aubert transform of a length-two induction with a normalized intertwiner. This module constructs the signed side of that comparison on the actual terminal maps of `MixedSequence`.

Let $0\to\delta\xrightarrow{j}I\xrightarrow{q}\pi\to0$ denote the resulting nonsplit sequence. For the pinned twist $\theta$ attached to a field automorphism $\sigma$ of square one, `CoTempered.MixedOperators.Signed` records a twisted endomorphism $L$ of the middle term, a twisted linear equivalence $S$ on the submodule and the identities

$$L j = r j S,\qquad q L=\beta A q.$$

Here $A$ is a linear equivalence on the quotient. Both constructions also require $A$ to intertwine the quotient action with its twist. The two scalars are separate arguments. The quotient of scalars is used later in the normalized comparison.

`TwistedAubert.GLComplex.Sequence.signed` uses a short exact sequence of compatible inputs $X,Y,Z$, the identification of the common twisting automorphism with the pinned twist, and specified terminal resolutions in degree $m$. The two terminal ends must be irreducible and admissible. The scalar endomorphism condition on $I$ gives nonsplitting. For one Borel Haar measure on the general linear group it requires, for every Schwartz–Bruhat test function, the twisted Euler traces of $X,Z$ through degree $m$ to equal $r$ times the twisted distribution of $(\delta,S)$ and $\beta$ times that of $(\pi,A)$, respectively.

The operator $L$ is `Resolves.signedOp` for $Y$, including the factor $(-1)^m$. Its twist relation follows from equivariance of the signed action on degree $m$. For each end, `Resolves.signedOp_eq_of_trace` uses the trace identity to identify the descended operator. The squares of the endpoint maps with the terminal projections commute by `ChainMap.induced_apply`. Compatibility of the degree maps with the signed operators and `Resolves.natural` then give the two displayed identities on vectors.

`Sequence.signedOfDetects` instead takes one detecting lift at each end. At the submodule end a lift $v$ has $p_X v\ne0$ and $p_X(\mathrm{op}_X v)=(-1)^m r S(p_Xv)$, and the analogous quotient formula uses $\beta A$. `TraceDiagram.alternating_signed` gives both Euler identities for the specified common Haar measure. These constructions leave identification of the endpoint scalars with the relevant packet signs and the normalized intertwining families to the application.
