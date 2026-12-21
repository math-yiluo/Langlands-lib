# Integral Weyl representatives in the three simply connected groups

In *A propos du lemme fondamental pondéré tordu*, §5.2, pp. 149–150,
Waldspurger lifts two Weyl elements to three normalizers to change
the endoscopic datum and its diagram together. `DiagramIntegralWeylStatement`
concerns the choice of the three representatives after the geometric
actions have been specified.

Use the [unramified diagram](DiagramUnramified.md) with \(g_1=1\).
The group `D.G` plays the role of \(M\), and `D.H` that of \(M'\).
The torus \(W\) of the connected twisted centralizer \(M_\eta\) maps
into \(T\) by inclusion in \(S\) followed by conjugation by \(g_0\).
This map over the separable closure is `referenceFixed`.

A `DiagramWeylMove` specifies three geometric torus automorphisms.

* The automorphism of \(T\) is induced by a point of the simply
  connected derived cover of the neutral fixed group of \(\theta\),
  normalizing the given reference torus \(R\) in that cover.
* The automorphism of \(W\) is induced by a point of \(M_\eta\).
  It intertwines with the first action under `referenceFixed`.
* The automorphism of the endoscopic reference torus is induced
  by a point of \(M'\).

These hypotheses impose no integrality on the representatives. In
particular they leave the identification of Weyl actions from root
data separate from the lifting assertion.

The statement gives `DiagramIntegralCover` for \(M\) and \(M_\eta\).
Each consists of a simply connected derived cover with a reductive
model mapping into the given model and cutting out the preimages of
integral points over \(F\) and over \(F^{\rm nr}\). For any such
models, the three automorphisms admit representatives \(n,a,m\)
integral over \(F^{\rm nr}\) on the respective simply connected
covers. The second is taken in the cover of \(M_\eta\) before
conjugation by \(g_0\). Both the first and second covers map into
\(M_{\rm SC}\) over \(F\), compatibly with the inclusions into \(M\).
The maps carry the whole unramified integral subgroup into the
corresponding subgroup of \(M_{\rm SC}\).

The lifting problem uses [integral transport of maximal tori](DiagramIntegralTransport.md)
at the twisted and endoscopic groups. In the fixed group cover,
one can realize the action on \(R\) by an
[integral Frobenius coboundary](DiagramWeylLang.md). Two representatives
with this action differ by a point of \(R\), whose image in \(T\)
acts trivially there.
