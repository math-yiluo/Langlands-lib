# From finite averages to trace class at joint levels

Let \(P_0\) project onto the genuine discrete spectrum, with no finite
level imposed. For a compact open subgroup \(L\) of the finite adelic
cover write \(F_L\) for integration of right translations against its
normalized indicator with respect to finite Haar measure. Define
`jointLevelAverage` on operators \(T\) by
\[
   T\longmapsto F_L T P_0.
\]
`jointLevelAverage_fixed` evaluates this operator on \(x\) as \(Tx\)
when \(P_0x=x\) and \(Tx\) is fixed by \(L\). The indicator integral
cancels its inverse mass, using positivity and finiteness of Haar measure
on the compact open subgroup.

`genuineLevelTraceClass_of_averages` assumes a nonempty finite selection
of places with tame complement and local splitting data. Suppose that
for each compact open \(L\) the operator \(A\) belongs to the complex span
of \(T^*T\) with \(T\) an integrated archimedean kernel for which
\(F_L T P_0\) is Hilbert–Schmidt. Then \(A\) satisfies
`KPGenuineLevelTraceClass`.

In fact, let \(Q\) be any joint fixed projection inside the genuine discrete
outside level and take \(L\) from `exists_jointCoverLevel` fixing its range.
The archimedean subgroup preserves that range by commutation with all the
finite translations and invariance of the genuine discrete spectrum.
As it acts isometrically, \(Q\) commutes with each archimedean translation
and hence with \(T\). Thus \(F_L T P_0 Q=TQ\), so \(TQ\) is Hilbert–Schmidt
by the operator ideal property. The identity
\(T^*TQ=(TQ)^*(TQ)\) gives trace class. Left multiplication by the outside
projection and passage to the span preserve trace class, which proves the
claim. The span and Hilbert–Schmidt hypotheses are inputs to this criterion.
