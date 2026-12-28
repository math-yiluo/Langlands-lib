# Local constancy of the factors on moving transversals

`MovingRowsStatement` derives a regularity property of the factors from
the pointwise ordinary kernel comparison in the Lie algebra transfer
argument for AGIKMS, *Local Intertwining Relations and Co-tempered
A-packets of Classical Groups*, Appendix D.3.

Take ordinary data \(D\) over a nonarchimedean local field of characteristic
zero with algebraic closure \(K\). Suppose the two kernels \(P,Q\) for a
common character satisfy `IsKernel` and `OrdinaryComparison K D P Q`.
Assume both members of every matching pair are regular, as is each
member of the stable class of every row.

Let \(y\) be any family of rows indexed by a topological space. Suppose two
fixed finite lists of continuous point maps give, at each parameter \(w\),
rational orbit representatives for the fibre matching \(y(w)\) in the
source and for the stable class of \(y(w)\) in the target, respectively.
Then for every entry \(X_i\) of the first list the function
\(w\mapsto\Delta(y(w),X_i(w))\) is locally constant. No continuity of the
chosen row point itself is required.
