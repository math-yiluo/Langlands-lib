# Absolute convergence for the finite-place sum on the adelic Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, p. 1228, use the sum of products with one epsilon factor.
`FiniteLeviSeries.Statement` treats the part indexed by finite places,
with the local epsilon map of VIII.4.4. It gives a sufficient criterion
for the absolute convergence in X.7.3, pp. 1231–1233, for that part.

## Local hypotheses

Let $V$ be the finite places under consideration and $s\subseteq V$ the
selected places. Use compatible charts of a rational twisted proper Levi
and a pure tensor of allowed tests $f_i$. `Conditions` requires the local
epsilon class to vanish on $f_i$ outside $s$. This records the vanishing
used to restrict the sum in X.7.2. At every selected place assume
`FinitePlaceHeight.Spans` and cuspidality of the epsilon class. For some
fixed split component and family of local twisted unitary representations,
require finite index of the central heights, `EpsilonSeries.Separation`
and rapid decrease of the trace coefficients of the epsilon class.
Separation includes reduction modulo proper induction and finiteness
for each level and central character. These are explicit inputs for the
integrable representative method.

## Representatives and the adelic function

Assume the indicated local, adelic and Fourier results and counted spectra
on the Levi model. Choose simultaneously compact representatives $u_i$
of the normalized constant terms, integrable almost compact representatives
$g_i$ of $\epsilon_i(f_i)$, and the local identifications with the finite
place groups. Take $g_i=0$ outside $s$. The sum of the tensors with $g_i$
in the $i$-th slot and $u_j$ elsewhere, passed to almost compact orbital
classes, is the value of `FiniteEpsilon.Family.total` on the given tensor.

For every compact adelic Levi test $v$, there is a system of smooth height
cuts of the function

$$
a \longmapsto
\left(\sum_{i\in V}g_i(a_i)\prod_{j\in V\setminus\{i\}}u_j(a_j)\right)
 v(\operatorname{rest}_V(a)),
$$

where the local coordinates are read through the chosen identifications
and `LeviProduct.rest` removes all components in $V$. At any finite level
containing $V$ the cuts inherit the outside units from $v$. At every level
the normalized height functions are continuous and integrable and satisfy
Fourier inversion everywhere. The integrals of the norms of their Fourier
transforms form a summable majorant independent of height. This includes
the empty selected set. Summands distinguished at an infinite place require
separate estimates.
