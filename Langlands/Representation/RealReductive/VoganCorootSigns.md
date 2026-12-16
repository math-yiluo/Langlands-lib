# Signs of restricted coroots

The sign calculus used for fine compact types in Vogan (1981), Chapter 4, especially pp. 180–185, relates products of compact half turns to additive relations among split coroots. Here the construction works for any normalized restricted root triple.

`VoganRealRootTriple.reflection` is the compact quarter turn viewed in the split normalizer. `ad_reflection` computes its action from the reflection formula on the split Lie algebra. Applying the formula twice shows that its square centralizes the split part. The compact centralizer lies in the zero Levi, giving `sign`. Its square is one by `RealCartanRootTriple.corootSign_sq`.

`ParabolicPair.splitPhase` takes a split vector to the complex exponential of that vector times πi. This is multiplicative in the additive input because the split algebra is abelian. `sign_phase` identifies the image of the sign under complexification with `splitPhase` of the coroot by `corootSign_eq_complexExp` from `CayleyLeviCenter`. Injectivity of complexification now gives equality of signs for equal coroots, the power rule for integer multiples and the product rule `sign_add_zsmul` for a sum with an integer multiple.
