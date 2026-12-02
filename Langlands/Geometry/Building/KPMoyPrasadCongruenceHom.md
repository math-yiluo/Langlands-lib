# The Moy–Prasad homomorphism from congruence models

Let \(K=F^{\mathrm{ur}}\), with integers \(\mathcal O_K\). For unramified
building data \(B\) whose maximal split torus has torus centralizer, fix an
apartment point \(x\). `MoyPrasadDepthModel` consists of a smooth integral
model of the ambient group with integral points \(G(K)_{x,t}\) in the
minimal congruent filtration. `moyPrasadDepthModel` chooses this model
from KP Theorem 8.5.2, and `moyPrasadDepthLie` takes its Lie lattice in
the generic Lie algebra, as in KP §13.3.1.

`MoyPrasadCongruenceRange` is alternative (2) of KP §13.5. For
\(r=r_0+n\), \(0\le r_0<1\), \(n\ge1\), and \(r\le s\le r_0+2n\),
`MoyPrasadCongruenceData` takes a smooth model \(N\) at depth \(r_0\) and
a smooth model \(M\) at depth \(s-n\). It records the identifications
\(N_n=G(K)_{x,r}\), \(L_{N,n}=\mathfrak g(K)_{x,r}\), and
\(L_{M,n}=\mathfrak g(K)_{x,s}\), and the containment
\(L_{N,2n}\subseteq L_{M,n}\). The group identification comes from
KP Proposition 8.5.16. The lattice identifications are those of the smooth
congruence models.

`MoyPrasadCongruenceData.hom` uses `truncatedCongruenceLieHom` at levels
\(n\) and \(2n\), i.e. Proposition A.5.19 followed by the projection
to \(L_{N,n}/(L_{N,n}\cap L_{M,n})\). The recorded identifications
express it as a `MoyPrasadHom` on \(G(K)_{x,r}\) with values in the
additive depth quotient. The quotient uses the pullback of the
depth-\(s\) lattice to the depth-\(r\) lattice, as in
`MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement`.
`IsMoyPrasadCongruenceHom` says that a homomorphism is this comparison
for some admissible models.

`MoyPrasadHom.Commutes` expresses compatibility with point and Lie maps on
representatives. When the point map preserves the depth-\(r\) subgroups
and the Lie map preserves both depth lattices, it is the commutative square
from the depth-\(r\) subgroups to the Lie quotients. The square descends
to the group quotients if the point map also preserves the depth-\(s\)
subgroups and those subgroups are normal in the corresponding depth-\(r\)
subgroups and contained in the kernels of the horizontal maps.

Source: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 8.5.2, Proposition 8.5.16, §13.3.1, the proof of Theorem 13.5.1
in the integer-shift range, and Proposition A.5.19. The corrections of
1 November 2024 have no entry for Theorem 13.5.1.
