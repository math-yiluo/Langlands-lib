# Finite representatives of the fine compact labels

For theta-stable data, `HasThetaStableData.fine_representatives` produces a
family indexed by $\mathrm{Fin}(n)$ containing exactly one representative of
each compact pair isomorphism class of fine labels in the given universe.

Write $W$ for the span of coefficients from inducing-character vectors, and
$K$ for the maximal compact group of the Levi. The map `fineCoefficientShift`
is pullback by left multiplication on $K$. This preserves $W$ because it
changes only the linear functional in a coefficient. For each fine label
$\mu$, choose a nonzero inducing-character vector $x$. The map
$$
F:\mu^*\longrightarrow W,\qquad F(l)(y)=l(\mu(y)x)
$$
therefore carries $l\circ\mu(k)$ to the pullback of $F(l)$ by $k$. Its
transpose, using the identification of $\mu$ with its double dual, intertwines
the transposed shifts on $W^*$ with $\mu$. It sends evaluation at the identity
to $x$, so it is nonzero.

Choose one label in each isomorphism class represented by a fine label.
Since $W$ is finite dimensional by the finite sampling argument, the result
`VoganCompactType.finite_quotients` applies to the transposed maps and gives
finiteness of this set of classes. A bijection with a finite ordinal gives
the required indexing.
