# Evaluation of operator products at a joint approximate eigenvector

For a `Langlands.Analysis.RayleighSystem` and a filter $F$ of pairs $(n,v)$,
`HasValue F u b` means that for every fixed word $w$ in the operators $T_i(n)$,
\[
  J w(T(n))\big(u(n,v)-b v\big)\longrightarrow 0.
\]
Here $J$ is the given map to the inner product space. This strengthens the
usual approximate eigenvector equation to allow further compositions on a
common domain. Neither continuity nor uniform boundedness of the operators
is assumed.

`select_wordValues` applies `select_unitFilter` when the filter of unit
vectors with the prescribed word tests is nontrivial. It gives a nontrivial
refinement and real $a_i$ with $\sum_i a_i^2=1$ such that $T_i(n)v$ has
value $a_i$. For the stronger convergence, induct on the word and use
`tendsto_op_zero` to add one more operator. Its double application to the
previous error stays bounded by `eventually_word_le_two` applied to two
longer words.

The relation respects real scaling and finite sums. If $T_iv$ has value
$a_i$ and $u$ has value $b$, then $T_i u$ has value $a_i b$. Indeed, decompose
the error into $T_i(u-bv)+b(T_iv-a_iv)$ and append $i$ to the testing word
in the first term. The reverse triangle inequality gives $\|Ju\|\to|b|$
when $\|Jv\|^2\to1$. In particular a vanishing family has value zero on
a nontrivial filter. Comparing the value of the sum of squares with the
energy equation gives the asserted normalization.

`hasValue_trace_pow` applies these rules to a matrix $M(n)$ over a ring
acting on the domain. Suppose its entries act as fixed real linear
combinations of the $T_i(n)$. Substitute $a_i$ for each operator to get
a real matrix $B$. Induction by left multiplication computes the value
of each entry of $M(n)^m$ acting on $v$, and summing the diagonal gives
$\operatorname{tr}(B^m)$ as the value of $\operatorname{tr}(M(n)^m)v$.
