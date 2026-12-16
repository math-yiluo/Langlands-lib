# Transport of matching away frames

`VirtualDatum.MatchesAway.pullback` starts with a frame for $Y$ matching a specified away entry and a family of changes of form. Let $e:X\to Y$ be a rational isomorphism intertwining the algebra action and Frobenius. If the forms on $X$ are the pullbacks of the given forms on $Y$, then $X$ matches the same away entry with those forms. The pullback is required at each away place. The twist trivialization is unchanged.

The proof composes the frame with the inverse of `Tate.primeToFiniteAdeleIso` for $e$. The action and Frobenius equations follow from `Tate.rationalHomMap_comp`. `VirtualAway.weilForm` abbreviates the away adelic Weil form for a rational dual-valued homomorphism. Its pullback law follows by specializing `rationalWeilAlongHom0BilinearMap_pullback` with `rationalWeilFunctoriality` and the prime-to-$p$ indices. Applying the law to inverse images of the frame vectors and evaluating at each place gives the required form equation.
