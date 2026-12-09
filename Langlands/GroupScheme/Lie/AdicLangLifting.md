# Lifting the Lang equation along a principal ideal

`langSurjective_of_adic_principal` concerns a smooth affine group scheme \(G\)
over a local ring \(R\), an \(R\)-algebra \(A\) complete for a principal ideal
\(I=(\pi)\), and a coefficient endomorphism \(\sigma\) fixing \(\pi\). It
deduces surjectivity of \(x\mapsto x^{-1}\sigma(x)\) on \(G(A)\) from Lang
surjectivity on \(G(A/I)\) and surjectivity of the scalar difference
\(\sigma_0-1\) on \(A/I\), where \(\sigma_0\) is induced by \(\sigma\).

For a square-zero ideal \(J\), `exists_lang_of_squareZero` identifies the
reduction kernel with derivations at the identity, or equivalently with
linear maps from the identity cotangent module to \(J\). Smoothness makes the
cotangent module finite projective, hence free over the local base. Naturality
of the derivation identification makes the Lang equation the difference of
postcomposition by the coefficient endomorphism and the identity. A basis of
the cotangent module reduces this equation to the scalar difference on \(J\).

In `exists_lang_lift`, formal smoothness of the coordinate algebra gives a
lift \(t\) of an approximate solution across a surjective coefficient map
with square-zero kernel. For target \(a\), the element
\(t a\,\sigma(t)^{-1}\) lies in the group reduction kernel. Solving
\(u^{-1}\sigma(u)=t a\,\sigma(t)^{-1}\) in that kernel makes \(ut\) a
solution with the same reduction as \(t\).

The transition from \(A/I^{r+1}\) to \(A/I^r\) has square-zero kernel for
\(r\ge 1\). Each element of this ideal is represented by \(\pi^r b\).
Multiplying a solution to \(\sigma_0(z)-z=\bar b\) by \(\pi^r\) after
lifting \(z\) gives the needed coefficient correction. The affine adic
point lemmas assemble the resulting compatible solutions and verify the
equation by equality at every reduction.

This lifting argument is used for the smooth affine group assertion in item
U4 of the unitary stable base-change design. Kottwitz credits Greenberg for
the connected-special-fibre application in *Base change for unit elements of
Hecke algebras*, Compositio Math. 60 (1986), §1, printed p. 240.
