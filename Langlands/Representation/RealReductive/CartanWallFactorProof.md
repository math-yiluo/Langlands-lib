# Reading the wall parameter at the coroot

`Langlands.RealReductive.cartanWallFactor` proves `CartanWallFactorStatement`. Complete $E$ to an $\mathfrak{sl}_2$ triple by the dagger construction in `CartanRootMultiplicity`. The bracket $[E,F]$ has label zero. Writing a complex Cartan vector as a real part plus an imaginary part shows that its eigenvalues on the two opposite root lines are negatives of each other and that it commutes with the zero root space.

Let $c(Y)$ be coordinate $i$ of $TY-Y$. Removing $c(Y)E$ from that difference leaves only strictly positive wall weights, by the condition on the signs of the labels. Both $H+c(H)E$ and $Y+c(Y)E$ have wall weight zero. Their bracket vanishes because $TH$ and $TY$ commute and replacing them by their weight-zero terms changes the bracket only in strictly positive weights. This last assertion follows by expanding the difference of the brackets and applying the weight-zero projection.

Expanding the resulting zero bracket gives $(2c(Y)-a c(H))E=0$. Since $E$ is a basis vector, $c(Y)=-sa$ with $s=-c(H)/2$. Substitution gives the claimed formula for all $Y$.
