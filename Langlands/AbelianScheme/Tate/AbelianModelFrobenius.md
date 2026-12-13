# Arithmetic Frobenius from an abelian model

Let $A$ be an abelian scheme over a finite field $F$, and put $q=\#F$. For every extension $k/F$, `precompPoints_arithmeticFrobeniusTest` identifies precomposition by the test morphism given by $x\mapsto x^q$ with postcomposition by the field Frobenius of $A$ on $k$-points. Indeed the formula for iterated Frobenius on an affine scheme identifies the test morphism with absolute Frobenius of degree one relative to $F$. Naturality of absolute Frobenius applied to a point gives the required identity.

Now let $k$ be an algebraic closure of $F$. Suppose a commutative group scheme over $k$ is identified with the pullback of $A$. The equivalence `abelianModelTateEquiv` takes the rational prime-adic Tate module of its sections to the rational Tate module of $A$ at the standard algebraic closure. It uses `modelTateEquiv` followed by the inverse of `rationalTestIso` for the chosen comparison of closures in `RationalTateGeometricPoint`.

`abelianModelTateEquiv_action` intertwines the model action from arithmetic Frobenius with `rationalTateFrobenius`. The point calculation changes the former to the Tate map of the field Frobenius endomorphism. This map commutes with the change of test scheme by `rationalTestRestrict_map`. The version `abelianModelTateEquiv_action_pow` for all natural powers follows by `modelTateAction_pow` and induction.
