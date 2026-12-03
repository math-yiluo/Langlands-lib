# The linear map on reduced apartments for fixed subgroup charts

Let \(G\) and \(H\) be connected reductive groups over a field. Let
\(\varphi:G\to H\) be a monomorphism under which every split central
torus of \(G\) remains central in \(H\). Given maximal split tori
\(i:S\hookrightarrow G\) and \(j:T\hookrightarrow H\), a torus
factorization \(f:S\to T\) identifies \(\varphi i\) with \(j f\) followed
by conjugation by a rational point of \(H\).
`FixedApartmentLinearStatement` says that \(f\) induces an injective
linear map on the reduced translation spaces. These spaces are the real
cocharacter spaces modulo the common kernels of their relative roots.
The equation with the quotient maps specifies the induced map.

In `fixedApartmentLinear`, the split component of \(G\) supplies all of
the directions in the source common kernel via
`relativeSplitCentralDirections`. Its composite with \(\varphi\) is
central. Conjugation fixes that composite, so its torus factor pairs to
zero with every relative root of \(H\). This allows the cocharacter map
to descend to the quotient. For injectivity, the monomorphism makes
every relative root of \(G\) a weight on the Lie algebra of \(H\) for the
action of \(S\). The weight-restriction theorem supplies a relative root
of \(H\) restricting to that weight, even after conjugating the ambient
torus. A direction sent into the ambient common kernel therefore lies
in the source common kernel.

`IsFixedPointRepresentation.mono_open_comp` gives the required
monomorphism for the composite of an open subgroup inclusion and the
represented fixed subgroup. `isSplitSubtorus_comp_mono` proves that the
image of a split subtorus under a monic map to a connected reductive
group is a closed split subtorus. It applies the closed-image theorem
for monomorphisms from smooth connected affine groups.

The centrality hypothesis is the reduction in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §12.3.2. The quotient map is
the derivative described before Proposition 14.4.1 (p. 498).
