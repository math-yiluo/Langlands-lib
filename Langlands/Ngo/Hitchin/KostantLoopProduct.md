# Geometric product for the twisted pinned group

`ToralTwist.KostantPair.Centralizer.geometricLoopProduct` applies the
loop presentation to the twisted adjoint representation. It computes
the groupoid on geometric points in the setting of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.15, p. 84, relative to a given
reference pair. Ngô uses the Kostant section as the reference.

Let $k$ and the extension $\Omega$ be algebraically closed. Take the
pinned group with its Kostant pair and centralizer comparison in good
characteristic, a reduced root datum with finite free lattices and a
compatible finite group of outer twists. Work on a smooth separated curve
with a line bundle, a finite set of closed marks and coordinates at them.
Fix a characteristic parameter over $\Omega$ which is regular semisimple
off the marks and a reference object `Y` in `lineHiggsFiber`.

The resulting `ProductPresentation` gives an equivalence to the full
geometric fibre and a bijection on isomorphism classes through its fields
`equivalence` and `classes`. Its objects use the product of local Springer
points in integral frames of `Y`, together with a global torsor for
the pullback of `lineGroup`. The arrows are the translating tuples and
global comparisons of `DiscLoopProduct`. In particular the condition on
the global factor uses the inverse translation.

The twisted group is reductive, hence smooth and affine. This supplies the
hypotheses for `geometricReferenceSections`. The characteristic and the
line centralizer have the required affineness, and the latter is smooth.
`lineGerbe` and `lineRegular_preimage` furnish the hypotheses on the open.
`linePunctureSections` uses the regular torus chart to give the puncture
sections. Applying `loopPresentation` with these data finishes the
construction. This concerns geometric points. It does not establish the
proper Deligne–Mumford quotient or homeomorphism of Proposition 4.15.1.
