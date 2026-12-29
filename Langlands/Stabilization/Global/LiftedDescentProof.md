# Proof of the supplementary character identification

`liftedDescent` proves `LiftedDescentStatement`. The helper `proportional`
uses the trace ideal, linearity and cyclicity hypotheses to apply the
first part of `LiftedAverageStatement` to a singleton. If `Pullback`
gives test scalar $c$ and lifted action scalar $a$, then for every family
index $i$ the trace of $T$ on $f(i)$ is $ca$ times the trace of $S$ at
the specified lift on $g(i)$. Both scalars are fixed before choosing $i$.

Transport the desired conclusion along the equality of marked rows and
choose the occurrence indexed by the specified standard module, lift and
placement. If it were marked, the chosen representative in the ambient
block would be one. The image of the supplementary lift would then be
conjugate to the identity. Membership in the kernel would put the lift
in the specified central subgroup, contradicting the hypothesis.

The ambient pullback gives a factor $w$ times the trace in the inducing
block. Expand this trace by the assumed identity `Descent.constantTerm`.
For each placement $k$, `Descent.Conjugates` supplies a pullback on the
Levi groups. Applying `proportional` again gives a factor $c_k$ times the
trace at the chosen occurrence $j$, since `Rows.trace` evaluates the
lifted trace on the descended test. Thus for each compatible family $X$,
\[
 T(f(X)) = w\sum_k\gamma_k c_k\,R.\mathrm{trace}(j,X)
         = \left(w\sum_k\gamma_k c_k\right) R.\mathrm{trace}(j,X).
\]
The coefficient is independent of $X$ and may vanish.
