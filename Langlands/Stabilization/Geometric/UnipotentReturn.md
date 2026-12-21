# Removing auxiliary places in the unipotent expansion

`UnipotentReturnStatement` gives a finite sum argument for comparing
noninvariant unipotent expansions before imposing a central character.
It is derived from Arthur, *A measure on the unipotent variety*,
Theorem 8.1, p. 1269 and the number field discussion on p. 1273,
and the splitting argument in *A stable trace formula I. General
expansions*, pp. 32–34, leading to (2.10).

Let \(V\subseteq S\) be the original and enlarged sets of places.
The intended indices \(\Lambda\) are Levi subgroups containing a fixed
minimal Levi, ordered by inclusion. Only finite lower intervals and
finite closed intervals are needed. Write \(W_M\) for the nonzero
weight of \(M\), in the application the order of its relative Weyl
group. For each \(M\), let \(U_M\) index the local unipotent orbits
at \(V\) and \(U'_M\) those at \(S\) used by the enlarged expansion.
Both families are finite. The functions \(a_M,b_M\) are the respective
coefficients, extended by zero on unused indices.

For every \(G\) assume equality of the two expansions on every test
\(f\) at \(V\). In each expansion the \(M\)-summand has weight
\(W_M/W_G\). The enlarged integral \(J'^G_M(y,f)\) includes extension
of \(f\) by the unit at \(S\setminus V\). Assume its splitting formula

\[
 J'^G_M(y,f)=\sum_{M\le L\le G}r_M^L(y)
    \sum_{x\in U_L} d_M^L(y,x)J^G_L(x,f).
\]

Here \(r\) evaluates the weighted integral at the added places on
the unit. The matrix \(d\), called `ind` in Lean, expresses induction
to \(L\) of the orbit remaining at \(V\) in the chosen orbital basis.
Only the diagonal family \(J^G_G(x,\cdot)\) must be linearly
independent for each \(G\).

Then the original coefficients are given by

\[
 a_G(x)=\sum_{M\le G}\frac{W_M}{W_G}
      \sum_{y\in U'_M} b_M(y) r_M^G(y)d_M^G(y,x).
\]

This is the unipotent analogue of the regrouping in (1.9) and (2.8).
For the application one uses smooth compactly supported tests on the
norm-one group, including when \(V\) consists only of archimedean
places. The statement requires the expansions, splitting with compatible
measures and linear independence on the chosen tests. Passing to
fixed central character and comparing the resulting basis coordinates
are separate steps.
