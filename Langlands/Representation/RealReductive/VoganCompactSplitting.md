# Invariant complements for the compact Levi actions

`VoganThetaParabolic.modelK` places the compact Levi Lie algebra in the compact pair of the connected compact model. It uses `intoModelK`, which views the model's entire complex Lie algebra as compact. The formula on real generators follows from the real and complex identifications of the two ambient compact Lie algebras.

The internal comparison of highest vectors needs invariant complements for both Lie actions. For a finite dimensional compact type, the absence of nontrivial Jordan chains identifies generalized eigenvectors of every real compact differential with eigenvectors. These span, and a basis of eigenvectors proves semisimplicity.

More generally `splitsInvariant_of_real` deduces the compact Lie algebra complement property from semisimplicity on real generators. Write a central element as $X+iY$ with $X,Y$ real using the compact complexification equivalence. Its bracket with $X$ vanishes, so the two summands act by commuting semisimple operators. Their sum is semisimple and the compact Lie algebra complete reducibility theorem applies.

For the model action use the real generator formula. For the determinant twist, the difference from the untwisted action is scalar at each Lie algebra element, so invariant subspaces and their invariant complements are unchanged.
