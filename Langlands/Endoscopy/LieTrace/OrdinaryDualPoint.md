# The ordinary endoscopic element on the common dual torus

The matrix datum of an `OrdinaryContext` specifies an element \(s\)
in the ambient dual group. Its commutation relation with the
endoscopic extension involves a cocycle cohomologous to the trivial
cocycle. This module derives a fixed dual torus point from these
hypotheses and checks the exact root subsystem it defines.

## The specified element

`dualEmbedding` precomposes a dual point with the isomorphism
\(\ell\) on cocharacters and then uses the embedding of the
endoscopic dual torus. Compatibility identifies it with the ambient
embedding of `dualS`. Every element of the endoscopic dual group
commutes with \(s\), in particular the embedded common torus does.
The centralizer clause of the ambient splitting gives `dualPoint`,
a lift of \(s\) through this injective embedding.

Under `CarriesRoots`, `dualPoint_subsystem` transports the
endoscopic splitting to the common lattices. The equivalence
`carriesRoots_iff_isRootSubpairing` supplies a transport for which
the root pairings agree. `TransferFactor.mem_endoscopic_roots_iff`
now identifies the roots of the transported endoscopic group with
the ambient roots whose coroots take value one on `dualPoint`.
Injectivity of the root and coroot maps converts this to the
coroot image condition `IsKappaSubsystem`.

## Removing the coboundary

`IsAdjustedPoint` asks for a point differing from `dualPoint` by
an ambient central element and fixed under the endoscopic dual
action in endoscopic coordinates. To prove `exists_adjustedPoint`,
choose the central element \(z\) in the coboundary witness from
`EndoscopicDatum.cohomologous`. For a section element \(g\) of the
endoscopic splitting the defining relation reads
\[
s g s^{-1}=z(g z^{-1} g^{-1})g.
\]
Thus \(g\) commutes with \(z^{-1}s\). The same centralizer clause
lifts \(z\) to the torus, and the section action and injectivity
of the endoscopic torus embedding give the required fixedness.

`IsAdjustedPoint.coroot` shows that the correction leaves every
ambient coroot value unchanged. Indeed a central torus element
acts on a nontrivial dual root homomorphism \(u\) by a scalar
\(a\) on its additive argument. If \(a\ne 1\), evaluating
\(u(ac)=u(c)\) at \(c=d/(a-1)\) would give \(u(d)=1\) for every
\(d\). This also proves `IsAdjustedPoint.subsystem` under
`CarriesRoots`. These results concern coroot evaluations and do
not identify the two characters on the entire cocharacter lattice.
