# Geometric points and Lie vectors of a descended affine cokernel

Let \(k\subset L\) be fields with \(L\) algebraically closed, and let
\(f:H\to G\) be a homomorphism of smooth affine \(k\)-groups. Suppose that
\(f':H'\to G'\) is a homomorphism of affine \(L\)-groups, with \(G'\)
commutative, and that isomorphisms \(e_H:H_L\cong H'\) and \(e_G:G_L\cong G'\)
satisfy \(e_G\circ f_L=f'\circ e_H\). Assume that \(H'\) and \(G'\) are connected
and that the full kernel of \(f'\) is smooth.

`AffineCokernelGeometricComparisonStatement` asserts that there is a
smooth, affine, commutative, connected \(k\)-group \(Q_0\) and a
homomorphism \(q_0:G\to Q_0\) over \(k\). Write
\(q'=(q_0)_L\circ e_G^{-1}:G'\to (Q_0)_L\). The maps induced by \(q'\)
on \(L\)-points and on dual-number Lie algebras are surjective. Their
kernels are the images of the maps induced by \(f'\). The Lie spaces
are viewed as modules over any scalar ring \(A\) mapping to \(L\).

`exists_affineCokernel_geometricComparison` transports connectedness of
\(H'\) and smoothness of the full kernel to \(H_L\) and the kernel of
\(f_L\) using \(e_H\) and `kernelSquareIso`. Connectedness and
commutativity of \(G'\) descend through \(e_G\) and the faithfully flat
quasi-compact extension. The closed schematic image of \(f\) is
normal in the commutative group \(G\). `affineNormalSubgroupQuotient`
gives \(q_0\) over \(k\) as the affine fppf quotient by that image.
The fppf quotient inherits smoothness and commutativity from \(G\),
and surjectivity gives connectedness. Base change of the quotient and
`SchematicImage.baseChange_range_inclusion` identify \((q_0)_L\) as the
fppf quotient by the schematic image of \(f_L\).

The fppf projection \(H_L\to\operatorname{im} f_L\) and the quotient
\((q_0)_L\) are surjective on \(L\)-points. The kernel of the quotient
therefore equals the image of \(f_L\) on points. Smoothness of \(H_L\)
gives smoothness of the schematic image, so the quotient map is smooth
and its differential is surjective. The kernel of that differential is
the Lie algebra of the schematic image. The smooth full kernel of \(f_L\)
makes the projection to the image smooth. Thus
`Lie.range_schematicImage_inclusion_of_smooth_kernel` identifies the
Lie algebra of the image with the range of the differential of \(f_L\).
The bijections induced by \(e_H\) and \(e_G\) transfer this exactness to
the maps induced by \(f'\) and \(q'\).

The construction uses the schematic image and affine normal subgroup
quotient of Milne, *Algebraic Groups* (2017), Theorem 3.34 and
Proposition 5.18. It gives the geometric cokernel used in the
special-fibre argument of Kaletha and Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), Proposition B.10.17, printed p. 695.
