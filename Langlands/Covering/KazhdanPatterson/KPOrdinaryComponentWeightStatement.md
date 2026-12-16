# Ordinary discrete weights at the selected finite places

Let $P$ be a closed irreducible summand of the canonical ordinary rank-two
Hilbert space and let $A$ be any set of subspaces containing $P$. Fix a finite
set $V$, continuous isomorphisms between the completion models with continuous
inverses, and local Haar measures $m_v$. At each $v\in V$ assume an
irreducible admissible representation $\tau_v$ occurs in $P$ via a nonzero
linear map intertwining the local action. The maps need no continuity assumption.

Write $T(f)$ for `kpAmbientTestProduct` and $w(B)$ for the trace of the
compression of $B$ to $P$, expressed as `kpDiscreteTraceWeight A B P`.
`KPOrdinaryComponentWeightStatement` asks for a fixed tuple $f^0$ with
$\Theta_{\tau_v}(f^0_v)=1$ for every $v$. For every bounded operator $L$
commuting with the displayed local actions and such that $T(f)L$ has trace-class
compression to the full discrete spectrum for every $f$, the conclusion is

$$
w(T(f)L)=w(T(f^0)L)\prod_{v\in V}\Theta_{\tau_v}(f_v).
$$

This internal specialization of `exists_kpFiniteTestProduct_trace` isolates the
finite characters in the ordinary discrete expansion. The scalar is evaluated
with a single tuple for all $L$. The assertion applies to residual as well as
cuspidal summands under the same occurrence and trace-class hypotheses.
