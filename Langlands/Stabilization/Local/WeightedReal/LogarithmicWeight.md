# The polynomial of a logarithmic weight

`LogarithmicWeightStatement` gives the calculation underlying J. Arthur,
*The local behaviour of weighted orbital integrals* (1988), p. 249,
(5.7) and Lemma 5.4. Fix a spectral parameter $\Lambda$ regular for all
chamber denominators and put $n=\dim\mathfrak a_M^G$. If the entries of a
smooth family on the line $it\Lambda$ are $\exp(tz_P)$, its value at the
origin is
$$
\frac{1}{n!}\sum_P \frac{z_P^n}{\theta_P(i\Lambda)}.
$$
Here $z_P$ already includes the imaginary unit as appropriate for the
chosen line. The measure factors belong to `theta`.

In particular if $z_P=\sum_i b_{P,i}u_i$ for fixed complex coefficients
and real variables $u_i$, the value is a homogeneous polynomial of degree
$n$ in the variables. The coefficients of the expansion indexed by ordered
$n$-tuples are independent of $u$. Taking $u_i=\log\|W_i\|$ gives exactly
the form of the products of logarithms in Lemma 5.4, allowing repeated
indices and also the empty product when $n=0$. The statement assumes the
chamber exponential identity on the line. Establishing it from the
representations in (5.7) is a separate step.
