# Aubert interchange on local GL classes

`Langlands.Endoscopy.Parameter.SwapInvolutionStatement W N` states involutivity of `swapClass` on `AClass .nonarchimedean W N` for any topological group `W` and natural dimension `N`. The two special linear coordinates are ordered Deligne, Arthur. No norm character or temperedness condition occurs.

This is a consequence of the Aubert dual formula of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.10 p. 29, PDF `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. In the application `W` is the Weil group of a nonarchimedean local field of characteristic zero. Swapping the two arguments twice restores each representative pointwise. `LocalGL` constructs the operation on the quotient, so this observation gives the expected class identity. This file states the identity without proving it.
