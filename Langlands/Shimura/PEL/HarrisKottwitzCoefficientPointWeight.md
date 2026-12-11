# Harris coefficient weights from a Tate Frobenius comparison

`TateFrobeniusPowerComparison T Q` says that a positive power \(T^d\) agrees through a linear equivalence with a positive power \(F^m\) of Tate Frobenius for an abelian scheme over a finite field \(k\), with \(|k|^m=Q^d\).

At a fixed geometric point of the Harris level, `cmHarrisCoefficientPoint_hasWeilEigenvalues` applies this comparison to inverse prime Tate monodromy. The framed representative gives a single local similitude \(a\) whose algebraic action identifies with the coefficient stalk operator and whose right multiplication identifies with inverse Tate monodromy. Iterating the right multiplication identity and composing the frame with the finite-field comparison gives `TateFrobeniusFrameAgreement` for \(a^d\). The algebraic weight theorem gives weight \(w\) for the complex eigenvalues of the stalk at cardinality \(Q\), where \(w\) is the central scalar weight.
