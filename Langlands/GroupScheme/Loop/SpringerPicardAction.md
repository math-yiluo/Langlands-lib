# Natural local Picard actions on Springer loci

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3, p. 42,
describes twisting by framed torsors and the action on loop cosets.
Here the input is a `CentralizerFamily` on the fixed invariant fibre.
Both the invariant target and the space with action are assumed separated
over the disc. The group \(G\) is affine there, and \(J\) is affine,
commutative, flat and locally of finite presentation.

`Picard.FunctorAction` combines actions of the groups of points with
the law that all coefficient maps respect them. For any image condition
\(U\), `CentralizerFamily.functorAction` takes the twisting actions
on the corresponding locus and uses `Picard.map_act` for that law.
The choices of representatives and twists may be made freely, as expressed
by `functorAction_val` using `Picard.act_val`. In particular, for a
regular point one twist computes the action on both the regular part
and the full fibre. This proves `regularInclusion_smul`.

`referenceLoop` evaluates the family at the reference section and
applies the resulting group map on the puncture. Assume in addition that
\(G\) is flat and locally of finite presentation. For \(j\) and \(g\)
loops in \(J\) and \(G\), respectively, `functorAction_coset` identifies
the underlying Grassmannian point of \(j\cdot[g]\) with
\([\theta(j)g]\), where \(\theta\) denotes `referenceLoop`.
Indeed `Picard.act_loop` changes the frame by the image of \(j\).
For the trivial torsor this action is multiplication on the left.
The formula is restricted to classes in the image of the coset maps.
