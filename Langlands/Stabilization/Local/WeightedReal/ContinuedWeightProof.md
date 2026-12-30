# Proof of analytic continuation on a compact type

## Analyticity of the normalized shifts

`continuedWeight_spec` first passes from real analyticity of every orbit
\(x\mapsto N_S(x)z\) to analyticity in operator norm. A finite basis
expansion expresses the operator as a sum of rank-one operators with fixed
coordinate functionals and analytic vector factors. Indeed, for a complex
basis \((e_i)\) of the compact type \(H\) with dual basis \((e_i^*)\),
\[
  N_S(x)z=\sum_i e_i^*(z)\,N_S(x)e_i .
\]
For each \(i\), sending \(v\) to the operator \(z\mapsto e_i^*(z)v\)
is continuous and real linear. The target space \(K_S\) is also finite
dimensional by surjectivity of \(N_S(x)\), so both spaces are complete.
The inverse of a unitary identification is its adjoint. Taking adjoints is continuous and
real linear, so the inverses are analytic as well. Composition is continuous
bilinear over the reals. This gives joint analyticity of
\(D_S(x,\Lambda)=N_S(x)^{-1}N_S(x+\Lambda)\) at each \((x,0)\).

## The operator limit and its scalar coordinates

Fixing \(x\) gives analyticity in \(\Lambda\) at zero. With both outer
operators equal to the identity, `operatorNormalization` now gives
convergence in operator norm at every base point. Write \(c_S(x,\Lambda)\)
for the canonical scalar correction, obtained from the half shift of the
regularized quotient. Then the sum
\[
  F(x,\Lambda)=\sum_S \theta_S(\Lambda)^{-1}
                    c_S(x,\Lambda)D_S(x,\Lambda)
\]
tends to \(W(x)\) as \(\Lambda\) tends to zero through the common
nonvanishing domain of the \(\theta_S\).

For each complex linear functional \(L\) on the endomorphism space, apply
\(L\) to the normalized shifts. The scalar chambers
\(T_S(x,\Lambda)=L(D_S(x,\Lambda))\) agree on adjacent walls by
`RankOneTransitions.wall` and are jointly real analytic by continuity
and real linearity of \(L\). Thus `axisContinuation` supplies an analytic
scalar weight for the canonical correction of \(T\). Complex linearity
passes the factors \(\theta_S(\Lambda)^{-1}c_S(x,\Lambda)\) through \(L\),
so the scalar sum is exactly \(L(F(x,\Lambda))\). Its limit is \(L(W(x))\)
by continuity. Uniqueness of the scalar weight identifies this function
with the analytic one supplied by `axisContinuation`.

Taking the coordinate functionals of a finite basis of endomorphisms and
reassembling the coordinates proves operator analyticity of \(W\). For an
analytic test matrix \(B(x)\), composition followed by the continuous
linear trace gives analyticity of
\(\operatorname{tr}(W(x)\circ B(x))\), the value of `weightedBlock`.

## Agreement and uniqueness on the base parameter space

Suppose \(x\) lies in `regularAxis`, where all individual factors are
analytic and nonzero. Applying the first argument to the translated maps
\(\Lambda\mapsto N_S(x+\Lambda)\) supplies both analytic hypotheses of
`pairedNormalization`. It proves regularity of the restored pair \(J,J'\)
and identifies its weight with `limitOp` for the ordinary regular
chambers. By `operatorNormalization` their sum also tends to \(W(x)\).
Density of the common \(\theta\)-domain makes the displacement filter
nontrivial, so this limit determines `limitOp` and hence the paired weight.

Finally `axisContinuation`, applied even to the zero functional, gives
density of `regularAxis` in the space of base parameters \(x\). Any
continuous extension of the paired values therefore agrees with the
continuous function \(W\) on a dense set, and consequently everywhere.
