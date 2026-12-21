# Finitely many central translates of the unipotent set meet a compact set

`TranslateFinitenessStatement` is a finiteness lemma for a global
K-group. Fix a compact subset of \(G_V\). Up to the common central torus
\(Z_V\), only finitely many rational central points bounded outside \(V\)
have a translate of the unipotent set meeting it. This file states the
lemma and does not prove it.

## Origin

James Arthur, *A stable trace formula III. Proof of the main theorems*,
Ann. of Math. 158 (2003), §9, p. 130, applies (9.3) with \(V=S\) and an
admissible function \(\dot f_S\in\mathcal H(G_S,\zeta_S)\). By (2.1) and
(2.2) of the same paper (§2, pp. 15–18), the result is a sum over
\(z\in Z(G)_{S,\mathfrak o}\) and
\(\dot\alpha_S\in\Gamma^{\mathcal E}_{\mathrm{unip}}(G,S,\zeta)\) of
coefficients times \(\dot f_{S,G}(z\dot\alpha_S)\). The term indexed by
\(z\) is supported on \(Z_S\,z\,\mathcal U\), where \(\mathcal U\) is the
unipotent set. Arthur then uses the linear independence of these linear
forms on admissible functions. For a test function with compact support
\(K\), this lemma shows that only finitely many classes \(z\) modulo
\(Z_S\) contribute. The coefficients of each such class can then be
isolated with the class functions of `CentralClassSeparationStatement`
in `CentralClassSeparation.lean`.

## Statement

Let \(F\) be a number field, \(G\) a global K-group (`GlobalKGroup`),
\(C\) its centre with local models (`GlobalCentre`) and \(Z\) a common
central torus (`GlobalCentralTorus`). Let \(V\) be a finite set of
places, \(j\) a tuple of local component indices on \(V\)
(`G.Indices V`) and \(K\) a subset of `G.ComponentPoints V j`, the
product over \(v\in V\) of the rational points of the local components
\(j(v)\). That product carries the product of the point topologies
`Component.pointTopology`.

If \(K\) is compact, there is a finite set \(s\) of rational points of
the centre with the following property. Let \(z\) lie in
`C.boundedOutside V`, the rational central points whose local image in
every component at every place outside \(V\) is bounded
(`Component.IsBoundedPoint`). Suppose some \(t\in Z_V\) (`Z.Points V`)
and some \(u\), unipotent at every \(v\in V\) (`Component.Unipotent`),
satisfy \(t\,z_V\,u\in K\). Here \(t\) acts through `Z.embedAt V j` and
\(z_V\) is `C.atIndices V j z`. Then \(z_V=t'\,w_V\) for some \(w\in s\)
and some \(t'\in Z_V\).

The hypothesis `IsCompact K` is part of the proposition. It sits after
the `letI` that installs the product topology, so the statement adds no
instance on `G.ComponentPoints V j`.

## Why it holds

Write \(Z_C\) for the centre and \(D=Z_C/Z\), a group of multiplicative
type over \(F\).

1. *Places in \(V\).* Take a faithful representation \(\sigma\) of the
   local component modulo the local torus. The point \(t\,z_v\) is
   central and semisimple and commutes with the unipotent \(u_v\). So
   \(\sigma(t\,z_v\,u_v)\) and \(\sigma(z_v)\) have the same
   characteristic polynomial. This polynomial ranges over a compact set
   because \(K\) is compact. On the closed subgroup \(D(F_v)\) of
   \(GL_n\), bounded eigenvalues force the image of \(z\) in \(D(F_v)\)
   into a compact set.
2. *Places outside \(V\).* The image of a bounded point is bounded. The
   bounded points of \(D(F_v)\) form a compact subgroup, which is
   \(D(\mathfrak o_v)\) for almost all \(v\).
3. *Discreteness.* The image of \(z\) in \(D(F)\) therefore lies in a
   compact subset of \(D(\mathbb A_F)\). Since \(D(F)\) is discrete in
   \(D(\mathbb A_F)\), only finitely many images occur. For each one,
   choose a preimage \(w\in Z_C(F)\).
4. *Kernel.* Two rational central points with the same image in
   \(D(F)\) differ by a point of \(Z(F)\). Its localization at \(V\) is
   the required \(t'\).

The local embeddings of \(Z\) and of the centre in a component \(j(v)\)
that is not the localization of a global component are related through
the frames. Both families are compatible with them (the `compatible`
fields of `CentralTorus` and `Centre`), so steps 1 and 4 apply at every
\(v\in V\).
