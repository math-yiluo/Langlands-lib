# Separating transferred classes on symmetric tests

`heckeBlockPullback` proves [HeckeBlockPullbackStatement](HeckeBlockPullback.md).
Fix a pullback `T` from classes of \(Y\) to classes of \(Z\), write
\(q=T.q\), and let \(U\) be the tensor coefficients at level \(V\).
The proof applies `Compatible.separate` and `Compatible.display` to the
same hypothesis `Compatible T U`. The invariance of the local weighted
sums and the diagonal action on \(U\) are both hypotheses at almost every
place.

## Direction of the pullback

For `Pullback.single`, the graph of `HeckeTransfer.transfer` gives
matching representatives of a class and its image. Replacing these by
any prescribed representatives \(a,d\) changes only finitely many local
classes. Thus `HeckeTransfer.satake` gives, at almost every place and
for every ambient double coset represented by \(g\),

\[
  \lambda_{d_v}(g)=\sum_y p_v(g)(y)\lambda_{a_v}(y),
\]

where \(p_v(g)\) is the finite pullback on \(Y\). For `Pullback.comp T S`
with class maps \(S:Y\to X\) and \(T:X\to Z\), the class map is
\(T.q\circ S.q\). A test travels in reverse order. First pull \(g\)
back by \(T\), then pull each term back by \(S\), obtaining
\(\sum_x p^T_v(g)(x)\,p^S_v(x)\). Choosing one representative of
\(S.q([a])\) makes the two evaluation identities apply to the same
intermediate family. On their common cofinite set the second identity
holds for every \(x\), so substitution proves the composite formula.

## Symmetry of convolution

Fix \(v\notin V\) where compatibility applies. Write \(p=p_v(g)\) and
let \(r_y\) represent the cosets \(zK_v\) in each supported double coset.
With \(\iota_v\) the single-place inclusion, `convolve_pulledTest` gives

\[
  (k*f)(x)=\sum_y p(y)\sum_{z\in r_y} f(\iota_v(z)^{-1}x).
\]

Suppose \(x'\) is obtained from \(x\) by applying the prescribed symmetry
at a place \(w\). If \(w\ne v\), symmetry of \(f\) identifies the two
sums term by term. If \(w=v\), put \(\varphi(z)=f(\iota_v(z)^{-1}x')\).
Replacing \(z\) by \(zu\) for \(u\in K_v\) inserts \(\iota_v(u^{-1})\)
on the left, so level invariance gives \(\varphi(zu)=\varphi(z)\).
`Invariant` therefore lets us replace \(\varphi(z)\) by
\(\varphi(\sigma_v z)\) in the weighted sum. Now both the translating
element and the argument have changed by \(\sigma_v\), giving
\(\varphi(\sigma_v z)=f(\iota_v(z)^{-1}x)\) by symmetry. This proves
`Invariant.preserves` without requiring the chosen transversals to be
stable under the symmetry.

## From local evaluations to a display

`Compatible.separate` argues by contradiction. Suppose no allowed test
distinguishes \(a,b\). Choose representatives of \(q([a])\) and
\(q([b])\). Outside the levels, the bad places and the exceptions to
compatibility and the two pullback formulas, every \(g\) supplies an
allowed `pulledTest`. It preserves symmetry as above, and
`transform_pulledTest` identifies the scalar in the assumed eigenrelation
with its transform. Thus its transforms at \(a,b\) must agree. By the
pullback formulas the two target evaluations agree for every \(g\), so
`Z.U.separates` identifies the local orbits. This is equality in the
[global quotient](HeckeClass.md), contradicting \(q([a])\ne q([b])\).
Excluding any further finite set of places leaves this argument intact,
since the quotient identifies families agreeing on a cofinite set.

Given the splitting of each tensor value and the condition that each
supported label maps to its row's image, `Compatible.display` uses these
as the `split` and `label` fields of [Display](HeckeBlockProjection.md).
Restricting the first conclusion to pairs in any finite set supplies the
remaining field. Labels with the same image require no separation.
