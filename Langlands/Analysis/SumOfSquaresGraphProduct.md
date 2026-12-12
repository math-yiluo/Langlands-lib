# Product rule on a closed joint graph

Let \(D\) be the common domain of a finite family \(X_i\) on a complex
inner-product space \(H\). Suppose a bounded operator \(M\) preserves \(D\)
and satisfies \(X_i Mx=M X_i x+C_i x\) there, with each \(C_i\) bounded on
\(H\).

`Langlands.Analysis.SumOfSquares.weightedGraphVector` extends this product
rule to the energy space of `Langlands.Analysis.SumOfSquaresResolvent`. The
map that sends \((u,(v_i)_i)\) to \((Mu,(Mv_i+C_i u)_i)\) is continuous on
the Hilbert product and preserves the joint graph over \(D\). It therefore
preserves its closure. The projection lemmas identify the first coordinate
with \(Mu\) and each weak derivative with \(Mv_i+C_i u\).
