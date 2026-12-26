# The scalar of a proper term after normalization of the test

Let \(R\) be a `ProperFamily` for induction data \(D\) and a normalized datum \(B\). A pair \(i=(l,q)\) of `R.Pair` consists of a proper Levi index and a regular twisted normalizer class. Write \(L=R.\mathrm{levi}(l)\), let \(C_L(q)\) be `LeviDatum.coefficient`, and put \(J=\mathtt{centralDeterminant}(B.\theta_a)\). Define
\[
  R.\mathrm{testWeight}(i)=C_L(q)\,J^{-1}.
\]
This is the scalar against the **original** test \(f\). Expanding `Datum.test_apply` and collecting the real factors gives the pointwise identity `ProperFamily.testWeight_mul`
\[
 C_L(q)\,B.\mathrm{test}(f,p,g)
 =R.\mathrm{testWeight}(i)\,\mathbf e(-\langle B.\mathrm{height}(g),p\rangle)\, f(g).
\]
In an expression using `B.test` the multiplier remains \(C_L(q)\). Multiplication of `B.test` by `testWeight` would insert the central factor twice.

For any representative \(d\) of \(q\), set \(u=d\theta\). By `LeviHeight.abs_fullDet` the absolute determinant of \(u-1\) modulo the twisted central heights is \(J\) times the absolute determinant modulo the ambient central heights. Substitution into the definition of \(C_L\) gives the equality `ProperFamily.testWeight_eq`
\[
 R.\mathrm{testWeight}(i)
 = |N_{G(F)}(M(F))/M(F)|^{-1}
   \big|\det(u-1\mid\mathfrak a_M/\mathfrak a_{\widetilde G})\big|^{-1}.
\]
This formula is independent of the representative. The Fourier character still depends on the normalized datum and the frequency.

## The measured diagonal family of \(\mathrm{GL}_2/\mathbb Q\)

`glTwoTestWeight` uses the common measured Borels of `glTwoFamily`. For a normalized datum with trivial \(\omega\) and either the identity or the pinned inverse transpose, this gives a family indexed by `Unit` with the prescribed diagonal rational Levi image and adelic unipotent radical. Applying `glTwoCoefficient` with `leviHeightAction` and the rational normalizer description from `glTwoFamily` gives the exchange matrix as the sole regular class. Since the family has one index, this class determines the unique regular pair. The quotient determinant is \(-2\) and the rational Weyl order is two, so \(C_L(q)=1/4\) in both cases.

The logarithm on the positive split centre is surjective onto the real character dual by `positiveCentreLogEquiv`. Consequently `Datum.log_θ` determines \(B.\theta_a\) uniquely. For the identity this gives \(B.\theta_a=1\) and `centralDeterminant_one` gives \(J=1\). For the pinned inverse transpose `Pinned.theta_log` gives \(B.\theta_a=-1\). The determinant character identifies the dual with a real line, so \(J=2\) by `Pinned.determinant`. This proves `centralDeterminant_pinned` for any normalized datum with this adelic automorphism.

| Automorphism | Class coefficient | \(J^{-1}\) from the test | Scalar against \(f\) |
| --- | ---: | ---: | ---: |
| Identity | \(1/4\) | \(1\) | \(1/4\) |
| Pinned inverse transpose | \(1/4\) | \(1/2\) | \(1/8\) |

The table concerns the scalar multiplying the Fourier character and the test function. Evaluation of an operator trace would require additional analytic data.

## Normalization and sources

The definition collects the factors of the discrete proper terms in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1205–1206, with the reciprocal Weyl order of Labesse and Waldspurger, *La formule des traces tordue d'après le Friday Morning Seminar*, chapter *Formules explicites*, section *Développement spectral fin*, proposition `spectrediscret` and the renormalization by \(j(\widetilde G)^{-1}\). The orbit count justifying the correction to the printed multiplier on p. 1205 is discussed in [ProperRealization](ProperRealization.md). The determinant identity is proved in [CentralHeightEmbedding](CentralHeightEmbedding.md).
