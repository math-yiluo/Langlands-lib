# Changing signs before a prescribed lower-root equation

`Wall.realDoubleWallSigns` proves `Wall.RealDoubleWallSigns` in arbitrary rank.
Let $B$ intertwine the compact and Lie actions from a real standard module to
the principal series of exponents $\tau$ and signs $e$. At adjacent positions
$b,b+1$ assume that the exponent difference is a natural number $k_1$ and
$k_1+e_b+e_{b+1}$ is odd. Flip the two signs there to obtain $e'$. At $r,r+1$
assume the same difference and parity conditions for $k_2,e'$ with $k_2>0$.

Assume that the compact Fourier coefficients of all $Bv$ at $b$ vanish in
modes $|j|<k_1$. Multiply these coefficients by $\operatorname{sgn}(j)$ and
sum, evaluating along the rotation at $r$. Assume for some $v$ that the
coefficient in mode $(e'_r+e'_{r+1})\bmod 2$ of this sum is nonzero. Then
`RootFunctional` holds with $\tau_r,\tau_{r+1}$ interchanged. This means there
is a nonzero Jacquet functional on the original module with these normalized
exponents annihilating the image of $E_{r+1,r}^{k_2}$.

The proof refines the second branch of
`RealInterlacedJacquet.exists_of_dichotomy`. The vanishing hypothesis and the
parity restriction give flatness of the sign multiplier on the image of $B$.
The resulting functional has signs $e'$ and unchanged normalized exponents.
Its Frobenius map has the specified nonzero rotation coefficient up to a
nonzero normalization. As in `RealBlockFlatJacquet.exists_of_comp`, the binomial
multiplier at $r$ is nonzero on this mode. `blockJacquet_comp_ne_zero` gives
nonvanishing of the composite, and `blockJacquet_pow_eq_zero` gives the root
equation from the binomial support. `expo_crossExp` identifies the transposed
exponent vector. The case $k_2=1$ gives a first-order equation for exterior
translation.
