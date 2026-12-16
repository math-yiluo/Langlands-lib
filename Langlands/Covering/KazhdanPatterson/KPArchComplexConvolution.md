# Haar normalization of twisted convolution powers

Let $p:H\to G$ be a proper surjective homomorphism of topological groups
with Haar measures $m$ and $\mu$. A character $\psi:H\to\mathbb C^\times$
defines `twistedPullback` by
$T_\psi f(x)=\psi(x)f(p(x))$. This is the operation used to pass from
complex matrices to test functions on a local cover.

`exists_convolution_scale` uses the fact that $p_*m$ is Haar and uniqueness
of Haar measure to write $p_*m=a\mu$ with $a>0$. For continuous compactly
supported $f,g$ on $G$ and any complex number $z$ this gives

$$T_\psi f *_m (z T_\psi g) = a z T_\psi (f *_\mu g).$$

The proof extracts $\psi(y)\psi(y^{-1}x)=\psi(x)$ before pushing the integral
forward. Thus the same $a$ works for every character and every pair of tests.

`exists_power_scale` assumes the twisted pullback of $f$ is continuous with
compact support. Under the local compactness, separation and countability
hypotheses of the ordered fibre convolution, its power of index $j$ is
$a^j T_\psi(f^{*(j+1)})$. The proof uses the successor formula for
`positiveConvolutionPower` and induction beginning with a single factor.
