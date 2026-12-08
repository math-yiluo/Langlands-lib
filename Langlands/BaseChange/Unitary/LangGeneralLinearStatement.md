# The integral general linear Lang equation

For a nonarchimedean local field \(F\), write \(\widehat{\mathcal O}\) for
`UnramifiedCompletion.Integers F`. The ring automorphism
`UnramifiedCompletion.arithmeticFrobenius F` acts on \(GL_n(\widehat{\mathcal O})\)
entrywise through `generalLinearArithmeticFrobenius F n`.
`LangSurjectiveGeneralLinearStatement` states that for all \(n\) and all
positive \(m\), every element of this group has the form
\(b^{-1}\operatorname{Fr}^{m}(b)\).

This is the general linear case of the integral Lang surjectivity in U4. The
arithmetic Frobenius automorphism gives condition (a), and the cases \(m=1\) and
\(m=l\) give (b) and (c) in R. E. Kottwitz, *Base change for unit elements of
Hecke algebras*, Compositio Math. 60 (1986), §1, printed p. 240
(`kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`). The
residue-field Lang equation is the corollary to Theorem 1 of S. Lang,
*Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), printed p. 557
(`lang-1956-algebraic-groups-over-finite-fields`, SHA-256
`665286caefaa894cf789f3b4ce3027accdf4d583836e8b13aafeab744373b44d`).
