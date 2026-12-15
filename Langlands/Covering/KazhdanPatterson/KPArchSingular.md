# Cancellation of a doubly averaged height-zero integral

For an infinite adelic test $f$, `singular` takes its left compact average at $n(x)kq(u)$, then integrates in the shear $x$ and right unitary parameter $k$. The complementary coordinate is $q(u)$. The two compact variables are independent. The left average has probability normalization, while the shear and right compact Haar measures can have arbitrary scale.

`singular_cancel` takes a split pair whose two `placeMass` values cancel with the given coefficient. The same signed combination of `singular` applied to the two split correlations vanishes for each $u$.

The proof uses the height density comparison `orbital_density`. For a bump $b$, consider the product $b(p(g))b(q(g))^2$. Its integral is positive because this is a nonnegative test nonzero at the identity. Its height density therefore has some nonzero value. Translation by `axis` at that height leaves $q$ unchanged and moves the nonzero density value to zero. This supplies a common reference function in the comparison.

Left compact averaging commutes with slicing because compact translations in the selected factor preserve $q$. Applying the comparison with the reference function relates the Abel value at zero of the slice extended by `squareBump` to the doubly averaged integral. The multiplier on the latter is the nonzero reference density. Multiplying `abel_slice_cancel` by the orbital value of the reference function and cancelling that density gives the result. No nonvanishing of the reference orbital value is required.
