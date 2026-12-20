# Trace class from a positive difference of cell diagonals

For the normalized indicator $v_m(x)$ of a cell in `PeriodCells`, `HasLimit T d` means that $\langle v_m(x),T v_m(x)\rangle$ tends to $d(x)$ almost everywhere. This makes explicit the convergence behind `PeriodCells.diagonal`. The limit agrees almost everywhere with that diagonal and is compatible with subtraction.

The main estimate is a converse to the use of the trace diagonal on cutoffs. On a finite measure space, assume `HasLimit` for $SS^*$ with limit $d$. For any orthonormal family $b_i$ and any finite set $F$, `HasLimit.bessel` gives
$$
  \sum_{i\in F}|(S b_i)(x)|^2 \le \operatorname{Re} d(x)
$$
almost everywhere. Indeed cell differentiation from `KPJointCellRows` applies to the finitely many functions $S b_i$. Bessel's inequality for $S^*v_m(x)$ bounds the sum of squares of their cell averages. Its right hand side is the real part of the cell pairing for $SS^*$, so the inequality passes to the limit.

Assume $d$ is integrable on each measurable cutoff and that the real parts of the cutoff integrals are eventually bounded above as the omitted masses tend to zero along a nontrivial filter. `HasLimit.isHilbertSchmidt` integrates the inequality on each cutoff. The finite sum on the left is integrable on the full space, so its omitted integral tends to zero. The bound therefore controls every finite sum of $\|S b_i\|^2$ for a Hilbert basis, proving that $S$ is Hilbert–Schmidt. The argument does not require nested cutoffs or a countable basis.

In `HasLimit.traceClass_of_difference` let $T=SS^*+Q$ with cell limits $d,g$ for $T,Q$ integrable on each cutoff. An eventual upper bound on the real parts of the differences of their cutoff integrals suffices for trace class of $SS^*$. Apply the preceding argument to $d-g$, then use the Hilbert–Schmidt adjoint and product theorems. This is an internal criterion for subtracting a continuous spectral contribution before trace class of the discrete square is known.
