# Frobenius on compactly supported cohomology

Let \(k\) have \(q\) elements, let \(\ell\) be a prime invertible in \(k\),
and let \(X\) be separated of finite type over \(k\). Write \(X_{\bar k}\)
for its geometric base change. The endomorphism of \(X\) given on functions
by \(a\mapsto a^q\) is a \(k\)-morphism. After base change it gives a
\(\bar k\)-morphism \(\Phi\) of \(X_{\bar k}\) that leaves the new scalars
alone. The finiteness of \(\Phi\) allows proper pullback.

`compactFrobenius ℓ X i` is \(\Phi^*\) on `compactGroup` of \(X_{\bar k}\)
in degree \(i\). The twist in `baseChangeModelFrobenius` is the identity,
and the iterate is one. `CompactFrobeniusStatement` asks for a
\(\overline{\mathbf Q}_\ell\)-linear isomorphism in each integer degree
from this group to the compactly supported cohomology of
`WeilSheaf.adicConstant k ℓ X.left` that takes \(\Phi^*\) to its
`frobeniusEnd`. The latter acts by **geometric** Frobenius. Thus on
geometric points the model morphism raises coordinates to the \(q\)-th
power, while on cohomology its pullback corresponds to the inverse of
arithmetic Frobenius.

This is an internal comparison for the constant coefficients used in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Propositions 8.1.6
and 8.1.13. Its two sides use `WeilConjectures.TraceFormula.BaseChange`
and `WeilConjectures.WeilSheaf.Cohomology` in `weil-conjectures` at
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The expected identification
comes from comparing Galois descent with model Frobenius pullback under
lower shriek, then computing degree \(i\) on the geometric point by
maps out of the unit shifted by \(-i\). The statement specifies the
operator in each degree and makes no naturality assertion for the chosen
isomorphisms.
