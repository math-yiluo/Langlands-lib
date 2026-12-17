# Matching split translates of complex radial powers

`KPSectionInfiniteSlices` requires matching of all paired split translates at the infinite places with the trivial-sign local star coordinate. The condition is imposed on rational matrices whose $n$th powers are regular semisimple. `kpSectionInfiniteSlices_of_archPowerFactors` proves it over a totally complex number field whenever the tests have the infinite factors specified by `HasArchPowerFactors`.

## Local calculation

Fix a complex place and a split parameter. Write $s$ for the local split scalar matrix. In the complex matrix model its image is again a scalar. Thus $sx$ has regular semisimple $n$th power if $x$ does. The centralizers of $sx$ and $x$ coincide, and right invariance and regularity pass to the quotient measure transported by this equality. On quotient representatives the orbital integral at $sx$ is exactly that at $x$ with the test translated by $s$.

`kpSection_complex_slice_match` diagonalizes the translated element using regularity of its power and applies `radial_powers_orbital` with this transported measure. The Weyl discriminants are invariant under the scalar multiples on both sides. In the cover test the translating power lift contributes trivial phase and projects to the $n$th power of the scalar. Applying `coverIntegral_eq` at the original trivial-sign star therefore gives the required translated integral, since $(sg)^n=s^n g^n$. The normalization of the target convolution powers absorbs the constant in the radial identity.
