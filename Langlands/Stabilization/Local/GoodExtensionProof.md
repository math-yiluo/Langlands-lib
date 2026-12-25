# Constructing the good extension

`Langlands.Stabilization.Local.GoodExtension.good` proves
`Langlands.Stabilization.Local.GoodExtension.Statement`, the arithmetic
construction for Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.7.6, p. 1236, and X.9, p. 1250. The proof
follows the remark of X.9: take a finite Galois extension \(K/F\) in
which the chosen places split completely and replace \(E\) by the
compositum \(EK\), which is a field of degree \([E:F]\) over \(K\).

## Proof

Apply `Langlands.Stabilization.Local.SplitAuxiliary.split` with lower
bound \(n+1\) to obtain a finite Galois extension \(K/F\) with
\([K:F]\ge n+1\), in which every place of \(S\) and every infinite place
has exactly \([K:F]\) prolongations, each with completion isomorphic to
\(F_v\) over \(F_v\). Form the compositum \(L=KE\) by
`Langlands.Stabilization.Local.GoodExtension.compositum`. It is Galois
over \(K\), generated over \(K\) by the image of \(E\), and
\([L:K]\le [E:F]\).

Choose one selected place \(v\), finite or infinite. Its set of
prolongations to \(K\) has positive cardinality \([K:F]\), even when
\(n=0\); this is why the lower bound is \(n+1\). At any such
prolongation \(w\) the completion is unchanged.
`GoodExtension.finite_full` or `GoodExtension.infinite_full` of
`Langlands.Stabilization.Local.FullLocalDegree` now gives
\([L:K]=[E:F]\), using the uniqueness of the prolongation of \(v\)
to \(E\).

Finally, at each selected place the cardinality bound
\(n\le n+1\le [K:F]\) gives an embedding of `Fin n` into the places
above it in \(K\). At every place \(w\) above it in \(K\) the completion
is \(F_v\), and the same local degree calculation proves that \(w\) has
a single prolongation to \(L\). Taking \(n=3\) supplies the
distinguished place and two further places in the remark of X.9.
