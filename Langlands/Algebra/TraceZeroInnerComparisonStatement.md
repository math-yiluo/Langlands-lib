# Matching invariant forms under an inner identification

`Langlands.CentralSimple.TraceZeroInnerComparisonStatement` is a criterion
for recognizing the split and division sides of a single trace comparison
in `KottwitzHilbert.TraceDecomposition`.

Let $E/K$ be a finite extension of fields of characteristic zero. Let $D$
be a central division algebra over $E$ of reduced degree $d$ and $V$ an
$E$-space of dimension $d$. Write $S$ for the trace-zero subspace of
$\operatorname{End}_E(V)$ and $T$ for the reduced-trace-zero subspace of $D$.
Suppose that over an extension $L/K$ we have an $L$-algebra isomorphism

$$e:L\otimes_K D\longrightarrow L\otimes_K\operatorname{End}_E(V)$$

carrying each $1\otimes a$ for $a\in E$ to the corresponding scalar.
Let $B$ be a nonzero symmetric invariant $K$-bilinear form on $S$ and
$q:T\to K$ a function. Assume for each $x\in T$ that $e(1\otimes x)$
has a lift $z\in L\otimes_K S$ along the extended inclusion, with
$B_L(z,z)=q(x)$ in $L$.

The conclusion is a single surjective $K$-linear functional $l:E\to K$
satisfying both

$$B(s,t)=l(\operatorname{tr}_E(st)),\qquad
q(x)=l(\operatorname{Trd}_{D/E}(x^2)).$$

The criterion is internal. The first identity is the split invariant-form
calculation `TraceZeroInvariantFormStatement`. The second is motivated by
uniqueness of cyclic linear functionals with a prescribed restriction to
the center, as in `eq_trace_mul_reducedTrace` and `traceFunctionalConstant_congr`.
Applying this criterion to a Lie subalgebra requires producing the algebra
isomorphism and verifying the comparison after extension of scalars.
