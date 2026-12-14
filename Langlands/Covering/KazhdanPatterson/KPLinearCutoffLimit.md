# Ordinary cutoff traces and comparison of constant terms

For a closed subspace $P$ of an $L^2$ space, `RankTwoMoments.subspaceCutoffTrace` extends a bounded operator on $P$ by zero on $P^\perp$ and applies the indicator multiplier on the left before taking the trace on the full space. For a trace-class operator, rectangular cyclicity identifies the trace of the extension with the subspace trace, since orthogonal projection composed with inclusion is the identity. Thus `kpIndicator_trace_tendsto` removes the multiplier whenever the omitted measure tends to zero.

`ordinaryCutoffTrace` applies this construction to the compression `ordinaryDiscrete` of an ambient operator to the full discrete spectrum of the canonical quotient. In particular one may take the product of the outside word operator and the ordinary test. `ordinaryCutoffTrace_tendsto` assumes trace class of the compression. The cutoff set need not preserve the discrete subspace.

## Comparison along a common truncation parameter

`LineAsymptotic` describes a family $F_i(w)$ indexed by a truncation and a word. With $r_i$ real it requires
$$F_i(w)=r_i b(w)+t(w)+o(1),$$
where `LineTrace` holds for $t$ with a common summable family of induction lines. This internal condition is intended for the part of a truncated trace remaining after the discrete contribution has been subtracted.

In `compare_of_cutoff`, suppose $r_i\to+\infty$ along a nontrivial filter. Let $G_i,O_i$ be the two truncated discrete contributions, converging to $T,U$. Assume the displayed asymptotic for $F_i$ and its analogue for $J_i$ with slope $c$ and line contribution $u$. If
$$(G_i+F_i)-(O_i+J_i)=r_i a+o(1)$$
word by word, the conclusion is $T+t=U+u$. Indeed, subtraction gives convergence of $r_i(a-b+c)$ to the difference of these constant terms. Multiplication by $1/r_i$ shows that $a-b+c$ vanishes. Hence the limit vanishes as well. This permits word-dependent slopes without imposing an equality of slopes as an extra assumption. Establishing these asymptotics for automorphic kernels remains a separate problem.
