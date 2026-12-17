# Proof of transport on Picard components

`Langlands.Ngo.Local.picardComponentTransport` proves
[`PicardComponentTransportStatement`](PicardComponentTransport.md).
The setting comes from Ngô, *Le lemme fondamental pour les algèbres
de Lie*, (3.9.1), Lemmas 3.9.3–4 and Proposition 3.9.7, pp. 50–53.
Write \(X\) and \(Y\) for the component groups of the Picard groups
of the neutral and full models, respectively. The proof assumes
the surjection \(g:X\to Y\), the two descriptions of \(X\) by
coinvariants and the two descriptions of \(\ker g\) by central classes.

Conjugate the homomorphism \(m\) of coinvariant groups by the two
identifications of \(X\), setting
\(U=(e')^{-1}me\). The assumed formulas for the loop valuations
and for the central classes give
\[
Uu_0(x)=u_0(Sx),\qquad Ue^{-1}c(z)=(e')^{-1}c'(Zz).
\]
By exactness the second identity implies that \(gU\) kills
\(\ker g\). The private lemma `descendTransport` applies
`MonoidHom.liftOfSurjective` to obtain \(V\) with \(Vg=gU\).
Evaluating this equation on a cocharacter class gives the asserted
formula on the full component group.

If \(m\) is bijective, so is \(U\), hence \(V\) is surjective.
For injectivity lift two elements along \(g\). If their images
under \(V\) agree, \(U\) takes the quotient of their lifts into
the second central image. Surjectivity of \(Z\) and injectivity
of \(U\) put that quotient in the first central image, so the
original elements agree.

Over the algebraically closed field `picardLoop_surjective`
and `componentProjection_surjective` give surjectivity of \(u_0\).
Thus its values determine \(U\), and surjectivity of \(g\)
determines \(V\). For continuous homomorphisms on the geometric
Picard groups satisfying the two compatibility equations, projecting
those equations to components gives the same characterization.
