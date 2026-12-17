# Local finite presentation of a cokernel

`locallyPresentedCokernel` works over the pullback of any commutative
condensed ring. For a map between pro-étale locally free modules, the
cokernel is pro-étale locally finitely presented. This auxiliary result
follows directly from the finite free presentation definition and
the pullback criteria in
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor`.

First trivialize the source on a pro-étale cover. The target stays locally
free by pullback, so it becomes free on a second cover on which the source
is still free. Pullbacks preserve cokernels. In the chosen bases the map
now presents its cokernel by two finite free modules. Transport this
presentation through the cokernel isomorphisms and apply locality of
finite presentation on the first cover.
