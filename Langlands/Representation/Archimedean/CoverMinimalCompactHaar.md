# Right Levi covariance in compact Haar \(L^2\)

For a minimal parabolic pair, the lifted Levi \(M\) lies in the lifted maximal
compact group \(K\). Given a representation \(\tau\) of \(M\) on a complex
normed space \(W\) by continuous linear maps, `minimalCompactHaar` is the
subspace of Haar \(L^2(K,W)\) where right translation by each \(m\in M\)
agrees with pointwise application of \(\tau(m^{-1})\).

Haar probability measure on \(K\) is right invariant, so each right
translation acts continuously on \(L^2\). The coefficient operators also
act continuously. The covariance subspace is the intersection of the
kernels of their differences, hence closed.

On continuous representatives, the \(L^2\) operators are the Haar classes
of the corresponding continuous functions. Haar measure has full support,
so equality of those classes gives pointwise equality. The map
`inducedFamilyCompactToLp` therefore takes values in `minimalCompactHaar`.
Conversely, `exists_inducedFamilyCompactToLp_eq_of_minimal` uses
`surjective_inducedFamilyToCompactSmooth_of_minimal` to extend any continuous
representative that is smooth along the compact one-parameter subgroups and
satisfies the covariance equations.
