# The trace of a compact character-weighted average

`Langlands.Analysis.CompactIntertwinerTraceStatement` uses a compact group \(K\)
with left-invariant probability measure \(\mu\), a jointly continuous Hilbert
representation \(\sigma\), and a continuous matrix representation \(\tau\).
Write \(W=\operatorname{Hom}_K(\mathbb C^d,H)\), and assume \(W\) is
finite-dimensional. For an operator \(B\) on \(H\) and a matrix \(S\), assume
that \(f\mapsto BfS\) induces the linear endomorphism \(C\) of \(W\). The
vectorwise integral of \(\operatorname{tr}(\tau(k^{-1})S)\sigma(k)B\) is then a
bounded trace-class operator on \(H\) with trace \(\operatorname{tr} C\).

This is the compact averaging calculation used in Labesse, *Pseudo-coefficients
très cuspidaux et K-théorie*, §7, proof of Proposition 12, printed p. 615.
The formulation follows by writing the character as the sum of its diagonal
matrix coefficients. Averaging each coefficient factors the integral through
intertwiners. In the trace, reversing the two factors gives the averaging
projection applied to \(BfS\), which is already equivariant.
