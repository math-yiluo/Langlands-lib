# Ordinary images belong to the geometric row locus

`ImageRowsStatement` supplies a geometric step in the ordinary Lie algebra
transfer argument used for AGIKMS, *Local Intertwining Relations and
Co-tempered A-packets of Classical Groups*, Appendix D.3. It follows from
the definitions of the admissible leg and the row locus and the weight
space decomposition of the ambient Lie algebra.

Let \(K/F\) be a separable closure with \(K\) algebraically closed. Fix an
ordinary context \(C\) for affine group schemes \(G,S,H\) locally of finite
type over \(F\). If `C.ImageAt y z` holds for rational Lie algebra elements
\(y\) of \(H\) and \(z\) of \(S\), then \(y\) lies in `C.Rows`. In other words,
there is a representative of \(y\) in the pinned torus over \(K\) and an
isomorphism of pinned tori inducing the specified cocharacter map for
which every root of \(S\) has nonzero differential on the transported
representative. No lift of \(z\) to the inner form is needed.
