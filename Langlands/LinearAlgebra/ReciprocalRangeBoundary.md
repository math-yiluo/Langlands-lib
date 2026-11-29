# The boundary map from a quotient kernel

`ReciprocalRangeBoundaryStatement` concerns left modules over a division ring and commuting linear maps `a : M → N` and `q : N → C` with endomorphisms `sM`, `sN`, and `sC`. The map `q` is surjective with `ker q = range a`. A linear map `p : M → U` has `ker p = range sM`. If `range sM` contains `ker a` and `range a` contains `ker sN`, there is an injective linear boundary from `ker sC` to `U`.

For any element of `ker sC`, choose a representative `y` in `N` using surjectivity of `q`. Commutation gives `q (sN y) = 0`, so exactness at `N` gives `x` in `M` with `a x = sN y`. The boundary sends the element to `p x` for each such pair. Lean constructs the map by taking a linear quotient of the subspace of lift pairs. The first kernel inclusion proves that the map descends, and the second proves injectivity.
