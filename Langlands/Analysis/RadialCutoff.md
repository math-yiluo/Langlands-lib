# The boundary pairing for smoothly cut off radial modes

This elementary analytic calculation supplies the exterior term of a
rank-one Green identity. It uses the coordinate $u$ relative to the
truncation height, after the volume density has been absorbed into the
radial functions. The target is any complex inner product space.

For a complex rate $t$ and a boundary vector $b$, `radialCutoff` is

$$
w_{t,b}(u)=\operatorname{smoothTransition}(2-u)e^{tu}b .
$$

It agrees with the exponential for $u\le 1$ and vanishes for $u\ge 2$.
For real $q$, `radialImage` applies $D_q f=qf-f''$.
The proof differentiates on neighborhoods where the cutoff is constant
to get $w(0)=b$, $w'(0)=tb$, $D_qw=(q-t^2)w$ for $u<1$, and
$D_qw=0$ for $u>2$.

`radialImage.green` uses the derivative of
$\langle f,g'\rangle-\langle f',g\rangle$. The terms containing both
first derivatives cancel. Since $q$ is real, the derivative equals
$\langle D_q f,g\rangle-\langle f,D_qg\rangle$. The fundamental theorem
of calculus gives the difference of the two integrals for smooth functions
vanishing at the upper endpoint. With $f=w_{s,b}$, $g=w_{t,c}$ and upper
endpoint two, `radialCutoff.green` obtains
$(\overline{s}-t)\langle b,c\rangle$. There is no restriction on the
signs of the real parts of the rates.
