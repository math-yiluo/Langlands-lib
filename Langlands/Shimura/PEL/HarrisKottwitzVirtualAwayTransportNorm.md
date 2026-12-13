# Prime-to-p adelic representatives of conjugate products

Let \(S\) be a number field with nonidentity involution \(\sigma\) and
fixed field \(T\). Write \(R=\mathbb A_f^p\) for the finite adeles of
\(\mathbb Q\) away from \(p\). The algebra map `component` evaluates
the adelic coefficient of a tensor at one retained place. For a finite
dimensional rational algebra these evaluations jointly detect equality.

Suppose \(a\in T^\times\) and \(b_w\in S\) equals one almost everywhere.
If, in each local tensor algebra, \(1\otimes b_w\) has the form
\(s_w(1\otimes a)\sigma(z_w)z_w\) with a local scalar unit and a tensor
unit, `exists_adelic_factor` produces a single \(s\in R^\times\) and a
single \(z\in(R\otimes_{\mathbb Q}S)^\times\) realizing all the equations.

Choose \(t\) moved by the involution and put \(l=\sigma(t)-t\), so
\(d=l^2\) lies in \(T^\times\). Apply
`exists_cofinite_adelicQuadraticNorm_of_field` to represent \(a^{-1}\)
by \(x^2-dy^2\) almost everywhere in finite adelic coordinates. After
restriction away from \(p\) and inclusion into the tensor algebra of
\(S\), the element \(u=x+ly\) satisfies
\((1\otimes a)\sigma(u)u=1\) almost everywhere. At places with this
identity and \(b_w=1\), take scalar one and the component of \(u\) with
inverse the component of \((1\otimes a)\sigma(u)\). Use the given local
solutions elsewhere. The resulting families of tensors and their inverses
have eventually integral coordinates. Reconstruct them by `ofCoordinates`
and verify the inverse identities by evaluation. The scalar and its
inverse belong to the restricted product since both are one almost
everywhere.

This is a derived restricted product argument for the change of local
forms in R. Kottwitz, *Points on some Shimura varieties over finite
fields*, JAMS 5 (1992), proof of Lemma 18.1, printed pp. 439–440,
especially the corrected polarization on p. 440.

Source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
