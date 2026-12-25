# The connected Aubert dual of a parabolically induced representation

Module: `Langlands.Representation.Aubert.General.RationalAubertOppositeInductionProof`.

## Statement

`rationalAubertOppositeInduction` proves `RationalAubertOppositeInductionStatement`
(module `Langlands.Representation.Aubert.General.RationalAubertOppositeInduction`),
the representation-level form of Theorem B.2.3(5) of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups* (arXiv:2410.13504v3, Appendix B, printed pp. 158–159).

Let \(G\) be a connected reductive group over a nonarchimedean local field \(k\),
with a maximal split torus, a generic cocharacter \(\nu\) and a linear order on the
simple roots. Let \(K\) be a set of simple roots, with a linear order on the simple
roots of the standard Levi scheme \(M_K\), let \(P_K = M_K \ltimes U_K\) be the
standard parabolic of \(K\), and let \(\bar P = M_K \ltimes \bar U\) be the opposite
parabolic given by a standard cocharacter \(\zeta\) of \(K\). Write \(D_G\) for the
connected Aubert functor (`rationalAubertFunctor`), \(D_M\) for the Aubert functor of
the Levi factor (`rationalLeviAubertFunctor`), and \(i_{P_K}\), \(i_{\bar P}\) for
normalized parabolic induction (`canonicalStandardInductionFunctor`,
`canonicalOppositeInductionFunctor`). The theorem gives a natural isomorphism
\[
    D_G \circ i_{P_K} \cong i_{\bar P} \circ D_M
\]
of functors on the finite-length smooth complex representations of \(M_K(k)\)
(precomposed with the inclusion of the full subcategory
`SmoothRep.finiteLengthProperty (levi i ν K)`).

## Proof

The proof is one application of
`rationalAubertOppositeInductionStatement_of_jacquet` (module
`Langlands.Representation.Aubert.General.RationalAubertOppositeInductionSelfAdjoint`)
to `rationalAubertFunctorJacquet` (module
`Langlands.Representation.Aubert.General.RationalAubertFunctorJacquetProof`), which
proves `RationalAubertFunctorJacquetStatement`.

`rationalAubertFunctorJacquet` gives the Jacquet comparison
\(r_{P_K} \circ D_G \cong D_M \circ r_{\bar P}\) on finite-length representations
of \(G(k)\), for the normalized Jacquet functors. The cited theorem turns this
into the induction comparison as follows. Write \(V\) for the smooth
contragredient on finite-length representations. The Library proves that the
Aubert functor is self-adjoint for the contragredient pairing
(`rationalAubertAdjunction`, used through
`rationalAubertSelfAdjunctionStatement_holds`), which gives adjunctions
\(D_G \dashv V D_G V\) and, by transport from the Levi scheme,
\(D_M \dashv V D_M V\). With Frobenius reciprocity \(r_{P_K} \dashv i_{P_K}\) and
\(r_{\bar P} \dashv i_{\bar P}\), uniqueness of right adjoints turns the Jacquet
comparison into \(V D_G V \circ i_{P_K} \cong i_{\bar P} \circ V D_M V\). Both
inductions commute with \(V\), and removing \(V\) from both sides gives the
statement.

## Relation to the source

AGIKMS (Theorem B.2.3(5), printed p. 159) state that for a parabolic \(P\) with
Levi component \(M\) and opposite parabolic \(\bar P\), the Aubert dual of
\(\mathrm{Ind}_P^G(\pi)\) is isomorphic to \(\mathrm{Ind}_{\bar P}^G(\hat\pi)\) for
finite-length \(\pi\); their proof of (5) is the citation [Ber2, Theorem 31(4)]
of Bernstein's notes. The route above, through self-adjointness and the Jacquet
compatibility of the Aubert functor, is the Library's; it proves the natural form
of the isomorphism, for standard parabolics \(P_K\).
