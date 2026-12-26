# Diagonal blocks of the intertwined distribution

`Langlands.Endoscopy.Tempered.pinnedTrace` proves
[`PinnedTraceStatement`](PinnedTraceStatement.md). Write $e_a$ and $p_a$ for
the inclusion and projection of the copy $\pi_a$ in the given splitting of
$R$, and $W(V)$ for the space of $(U,\chi)$-equivariant linear functionals on
$V$. No inequivalence between distinct copies is used.

## The Whittaker space of the sum

`PinnedTrace.decompose` sends $\ell\in W(R)$ to the family of restrictions
$(\ell e_a)_a$. Its inverse sends a family $(m_a)_a$ to $\sum_a m_a p_a$.
The two inverse laws follow from completeness $\sum_a e_a p_a=1$,
orthogonality $p_a e_b=0$ for $a\ne b$ and the retractions $p_a e_a=1$. By
hypothesis each $W(\pi_a)$ is zero or a line, hence finite-dimensional, and
the dimension formula for a finite product gives
$\dim W(R)=\sum_a\dim W(\pi_a)$.

## Trace expansion

As in `GenericCoefficientProof`, `admissibleSchur_scalarEndomorphism`
applied to $p_a T e_a$ gives a scalar $c_a$ with $p_a T e_a=c_a\,\mathrm{id}$.
For a Schwartz–Bruhat test $f$, the distribution twisted by $T$ is the trace
of the finite-rank operator $F=R(f)T$. Write $F=\sum_a e_a p_a F$. Since
$p_a F$ has finite rank, `FiniteRankEnd.trace_comp_of_hasNoetherianRange`
gives $\operatorname{tr}(e_a p_a F)=\operatorname{tr}(p_a F e_a)$. By
`Hecke.integratedAction_intertwiner` for $p_a$,
$$p_a F e_a=\pi_a(f)\,p_a T e_a=c_a\,\pi_a(f).$$
Hence
$$\operatorname{tr}(R(f)T)=\sum_a c_a\,\Theta_{\pi_a}(f).$$

## The contribution of one copy

Write $t_a=\sum_k b_k\Theta_{\pi_a}(f_k)$ for the scalar of the detection
hypothesis on the copy $a$. If $W(\pi_a)=0$ then $t_a=0$, so
$c_a t_a=0=\dim W(\pi_a)$.

Otherwise choose a nonzero $\ell\in W(\pi_a)$. Its pullback $\ell p_a$ lies
in $W(R)$, so the hypothesis on $T R(\epsilon)$, evaluated at $e_a y$, gives
$$\ell\bigl(p_a T R(\epsilon) e_a y\bigr)=\ell(p_a e_a y)=\ell(y).$$
Since $R(\epsilon)e_a=e_a\pi_a(\epsilon)$, the left side equals
$c_a\,\ell(\pi_a(\epsilon)y)=c_a t_a\,\ell(y)$. Cancelling the nonzero
functional $\ell$ gives $c_a t_a=1$, which is $\dim W(\pi_a)$ because this
space is a line.

## Conclusion

Substituting the trace expansion and interchanging the finite sums over $k$
and $a$,
$$\sum_k b_k\operatorname{tr}(R(f_k)T)=\sum_a c_a t_a
=\sum_a\dim W(\pi_a)=\dim W(R).$$
