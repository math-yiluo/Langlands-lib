# Simultaneous spherical projection on the cuspidal closure

`kpLinearSphericalSpace` consists of vectors in the canonical cuspidal
closure fixed by the standard infinite compact and by the local spherical
subgroups at every finite place outside a finite set $V$. It is closed
as an intersection of equalizers of continuous linear maps. Write $Q_V$
for its orthogonal projection `kpLinearSphericalProjection`. This construction
provides a possible commuting factor for traces of ordinary finite tests.

The range of $Q_V$ has the required outside invariance. If the realization
is spherical at infinity, `exists_kpLinearSphericalVector` provides a
nonzero vector in this space for one $V_0$ and hence for all $V$ containing
$V_0$. Thus $Q_V$ is nonzero for every such $V$.

At a place in $V$, local translations commute with all actions defining
the fixed space. For the infinite factor this follows by splitting the
adelic matrix group into a product, and for distinct finite places it is
`ofPlace_act_comm`. The local translation and its adjoint, given by
translation by the inverse, both preserve the fixed space. It follows
that the translation commutes with $Q_V$.

Finally suppose $Q_V$ is nonzero and $P(f)Q_V$ is trace class for every
tuple $f$ of finite tests, where $P(f)$ denotes `kpLinearClosureTestProduct`.
Then `exists_kpLinearSphericalProjection_trace_ne_zero` gives a tuple with
$\operatorname{tr}(P(f)Q_V)\ne 0$. This follows by applying the finite
positive-square detection lemma to $Q_V$ and using $Q_V^*Q_V=Q_V$.
The trace-class hypothesis is an input to this argument.
