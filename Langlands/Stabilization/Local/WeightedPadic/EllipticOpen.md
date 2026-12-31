# Openness of the strongly regular elliptic locus

`TraceCriterion.openElliptic` proves `OpenElliptic` for the cocharacter definition of ellipticity. Let \(p\) be strongly regular elliptic, let \(\theta\) denote the twist and put \(\sigma=\operatorname{Int}(p)\theta\). We work first with points \(zp\) where \(z\) is fixed by \(\sigma\).

## Semisimplicity on the slice

Over the algebraic closure take the Borel pair \((B,T)\) preserved by \(\sigma\) from the regular model. A positive power of \(\sigma\) is inner. The invariant Borel direction construction used in `CentralizerTorus` therefore applies. Its `fixed_le_torus` theorem puts the geometric fixed group in \(T\), using commutativity of the full centralizer. In particular the image of \(z\) is the image of a point of \(T\), hence also of \(B\). Composing the two automorphisms on the pair with conjugation by these points gives the Borel pair for \(\operatorname{Int}(z)\sigma\). This proves twisted semisimplicity of \(zp\).

## The same centralizer near the base point

`RegularSlice.geometricStabilizer_near` in `SliceStabilizer` gives equality of the two stabilizers on geometric points for \(z\) sufficiently close to the identity. To pass to subgroup functors, `fixed_eq_of_geometric` chooses closed models of the two fixed subgroups. They are smooth by Cartier's theorem in characteristic zero. Smooth closed subgroups over the algebraic closure agree if their rational point subgroups agree, and equality descends by faithfully flat base change. Thus one may reuse the original full model, including its commutativity and toral identity component. A cocharacter is fixed precisely when its range lies in the fixed subgroup functor. The same equality consequently preserves ellipticity.

By continuity of \(q\mapsto qp^{-1}\) this proves both properties on a neighborhood in the slice. `RegularSlice.near_with_conjugator` in `EllipticSlice` expresses each point sufficiently close to \(p\) as a twisted conjugate of a point in that neighborhood. The intertwining identity `adjointAt_conj` transports the regular model and the cocharacter condition, giving openness in the ambient rational points.
