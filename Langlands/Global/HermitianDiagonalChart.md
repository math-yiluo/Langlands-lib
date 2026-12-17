# Matrix coordinates for diagonal isometries

`IsDiagonalChart` expresses an adjoint relation over a commutative base
ring $R$. In a chart $e:B\simeq M_I(D)$ put $C=\operatorname{diag}(c_i)$
with each $c_i$ a unit. For involutions $\tau$ on $B$ and $\theta$ on $D$,
the condition is
$$e(x)^*C=Ce(\tau(x)),$$
where star means transpose followed by $\theta$. This is the adjoint
identity in `IsMatrixAdjoint` specialized to diagonal matrices and phrased
for an arbitrary coefficient ring. `isDiagonalChart_of_matrixAdjoint`
applies it directly to rational adjoints with Gram matrix `diagonalGramUnit`.

`IsDiagonalChart.isometryEquiv` identifies `τ.unitary` with the group of
$R$-linear automorphisms preserving `diagonalPair θ c`. The forward action
is multiplication of columns by $e(x)$. The proof writes the pairing as a
dot product and moves $e(x)$ across it using the adjoint identity. The
separation lemma `diagonalPair_separates` and faithfulness of matrix
multiplication on columns then show that pairing preservation is equivalent
to $\tau(x)x=1$.

Conversely, `diagonalIsometry_right` tests the image of $vt$ against the
image of every vector. The pairing is right linear in its second variable,
so separation and surjectivity give $g(vt)=g(v)t$. Expanding a vector in
coordinate columns now recovers $g$ as the action of some $e(x)$.
Surjectivity allows testing $x\tau(x)$ on columns in the image of $e(x)$,
where $\tau(x)x=1$ makes the action trivial. Thus $x$ has the two-sided
inverse $\tau(x)$, giving a unitary element even over a noncommutative ring.
