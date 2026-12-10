# Affine section lifting

`complexAffineSectionLifting` proves `ComplexAffineSectionLiftingStatement`.
It applies `complexAffineSectionLifting_of_cartanPolydisc` to
`complexCartanPolydiscSectionLifting`, the section-lifting form of Cartan's
Theorem B proved in `Langlands.Analysis.SeveralComplex.CartanCube.Final`.

The proof embeds the affine target \(Y\) as a closed subscheme of a complex affine
space \(B\). For a point \(b\) in an analytic open \(V\) of \(Y(\mathbb C)\), the
induced topology on \(Y(\mathbb C)\) writes \(V\) as the preimage of an ambient
open. A coordinate polydisc \(\Delta\) about the image of \(b\) inside that
ambient open gives the smaller neighborhood \(V'\) by preimage.

Write \(j:T\to X\) for the open immersion of the given affine open. The
morphism \(T\to B\) factors as a closed immersion \(i:T\to P\) followed by
the projection \(\pi:P\to B\) of a relative affine space. The proof pulls
the original epimorphism back along \(j\), pushes it forward along \(i\),
and analytifies on \(P\). The algebraic modules are coherent by the
pullback and closed pushforward coherence theorems. Analytification
preserves finite presentation, and Oka coherence of the scalar sheaf on
the smooth ambient scheme turns finite presentation into coherence.
Both pullback functors and the closed pushforward preserve epimorphisms.

Cartan section lifting gives surjectivity on sections over
\(\pi^{\mathrm{an},-1}(\Delta)\). The comparison of closed direct images
identifies those sections with sections on its inverse image in
\(T(\mathbb C)\). This inverse image is the pullback along \(j^{\mathrm{an}}\)
of \(U(\mathbb C)\cap(f^{\mathrm{an}})^{-1}(V')\). The open-immersion
comparison and the pullback adjunction unit identify the sections on
these opens. The comparisons are natural, so the two identifications
transfer surjectivity to the original map on the smaller open.
