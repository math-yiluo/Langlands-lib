# Invariant forms on trace-zero endomorphisms

`Langlands.CentralSimple.traceZeroInvariantForm` proves
`TraceZeroInvariantFormStatement` for finite-dimensional $E$-spaces $V$
with the compatible scalar action of $K$. If $V=0$, any bilinear form
on the trace-zero subspace is zero, contrary to the hypothesis.

Otherwise $n=\dim_E V$ is invertible in $E$ by characteristic zero. The map

$$P(X)=X-\frac{\operatorname{tr}_E(X)}n\,1$$

projects onto the trace-zero endomorphisms. It preserves commutators because
scalar operators commute with all endomorphisms and every commutator has
trace zero. In particular $(X,Y)\mapsto B(P(X),P(Y))$ is symmetric,
$K$-bilinear and invariant on the full endomorphism algebra.

Choosing a basis transports this extended pairing to matrices. The lemma
`InvariantMatrixPairing.exists_transfer` then expresses it on trace-zero
first arguments as $l(\operatorname{tr}_E(XY))$. Restriction gives the
claimed formula for $B$ since $P$ fixes its domain. Finally $B\ne 0$
implies $l(z)\ne 0$ for some $z$. Every $k\in K$ has preimage
$(k/l(z))z$ under $l$.
