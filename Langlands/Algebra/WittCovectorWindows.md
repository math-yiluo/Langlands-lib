# Finite windows of Witt covectors

`WittCovector.window` takes entries \(-n,\ldots,0\) in
Witt coordinate order. `addWindow`, `negWindow`, and
`smulWindow` compute a selected output entry on such a
window. The scalar uses the inverse Witt Frobenius twist
associated to the length.

Suppose the input tails from index \(-N\) leftward lie in
an ideal \(I\) with \(I^{m+1}=0\). For output entry \(-i\),
all window parameters at least \(\max(N,i)+m\) give the
same value. In a one-step extension of the window, the
nilpotent initial-entry lemma permits replacing the new
entry by zero. The resulting window is the Verschiebung
of the old one. Additivity handles sums and negation,
and the Witt projection formula handles scalar
multiplication.

This proves the stabilization needed for the covector
operations in Fontaine, *Groupes p-divisibles sur les
corps locaux*, Chapter II, §§1.4–1.6 and 2, pp. 73–85.
[Fontaine](https://numdam.org/item/AST_1977__47-48__1_0/)
