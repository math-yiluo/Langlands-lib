# The weighted elliptic orbital kernel in Harris ball coordinates

Let \(z_i\) be the unit phases of the positive eigenlines divided by the phase of the negative eigenline. In the elliptic model the inverse power is taken on \(1+\sum_i(1-z_i)x_i\) for positive orthant coordinates \(x_i\). The weight is \(\prod_i|1-z_i|\) times the compact gap product \(\prod_{i<j}|z_i-z_j|\).

`HarrisEllipticWeightedOrbitalKernelStatement` gives a uniform bound when \(z_i\ne1\) and the exponent exceeds the number of orthant coordinates. Choose \(k\) minimizing \(d_k=|1-z_k|\). Integration in the \(k\)-th coordinate costs a factor \(1/d_k\) and decreases the inverse power by one. If the imaginary slope has absolute value at least \(d_k/2\), the complex affine line estimate gives this bound. Otherwise the real slope is at least \(d_k/2\), and the real inverse-power integral gives it. The remaining real slopes equal \(d_i^2/2\), so the orthant formula gives factors \(1/d_i^2\) for \(i\ne k\).

Each compact gap involving \(k\) is at most \(2d_i\) by minimality, and the other gaps are at most two. The compact gap product therefore cancels one factor of \(1/d_i\) for each \(i\ne k\). The remaining gap weight cancels the other factors and gives the uniform bound.
