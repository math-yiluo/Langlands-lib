# Lowering with a weight-preserving term

Let \(H,Y,C\) be complex linear endomorphisms. Suppose \(H\)
acts locally finitely, \(Y\) is injective, \(YH=(H+a)Y\)
for a nonzero scalar \(a\), and \(C\) commutes with \(H\).
If \(Yv=Cv\), then \(v=0\).

Indeed, take the finite-dimensional invariant subspace \(W\)
spanned by the iterates of \(H\) on \(v\). The shift relation
gives \(YW\subseteq CW\). Since \(Y\) is injective, both images
have the same dimension and are equal. The map \(S=Y^{-1}C\)
on \(W\) is therefore invertible. It satisfies
\(S^{-1}H|_W S=H|_W+a\). Taking the trace gives
\(a\dim W=0\), so \(W=0\).

Apply this argument to the equality \(Yv=(c-C)v\) for each
scalar \(c\). Each \(Y+C-c\) is injective. Factoring a nonzero
complex polynomial into its linear factors then gives
injectivity of the corresponding polynomial in \(Y+C\).
For an \(\mathfrak{sl}_2\) triple with locally finite negative
Cartan spectrum, the lowering operator satisfies the shift
relation with \(a=2\) and is injective. This is the operator
setting of Wallach, *Real Reductive Groups I*, §§8.3.8–8.3.9.
