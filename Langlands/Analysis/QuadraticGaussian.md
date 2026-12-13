# Diagonal Gaussians and dilation

`Langlands.Analysis.QuadraticPhase` uses the real Fourier transform with
character $e^{-2\pi i\langle x,y\rangle}$. For a finite family $b$ of
complex coefficients the three definitions `kernel`, `factor` and `dual`
are
$$
 K_b(x)=\exp\left(-\sum_j b_j x_j^2\right),\qquad
 C(b)=\prod_j(\pi/b_j)^{1/2},\qquad D(b)_j=\pi^2/b_j.
$$
The square root here is the complex power with exponent $1/2$.
These quantities arise by collecting terms in Mathlib's
`GaussianFourier.integral_cexp_neg_sum_mul_add` with linear coefficients
$-2\pi i y_j$. For $\Re b_j>0$, `kernel_integrable` and `kernel_fourier`
transfer that integral and its integrability lemma to Euclidean space by
`PiLp.volume_preserving_toLp`, giving $\widehat K_b=C(b)K_{D(b)}$.

For integrable $f,g$, `scaled_pairing` gives
$$
 \int f(x)\widehat g(sx)\,dx=\int \widehat f(sy)g(y)\,dy.
$$
It applies `VectorFourier.integral_fourierIntegral_smul_eq_flip` to the
symmetric bilinear pairing $s\langle x,y\rangle$.

The remaining lemmas prepare passage to purely imaginary coefficients.
If $\Re b_j\ge0$, `norm_kernel_le` bounds $|K_b|$ by one and
`dual_nonneg` gives $\Re D(b)_j\ge0$ by complex division. If every
$b_j$ has nonzero imaginary part, `factor_ne` and `factor_continuousAt`
give nonvanishing and continuity of $C$ at $b$. Indeed $\pi/b_j$ has
nonzero imaginary part too, so lies in the slit plane of the complex power.
