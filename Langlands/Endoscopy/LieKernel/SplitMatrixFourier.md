# The trace pairing and integration over an upper triangular line

Write $\lambda$ for `lam ψ`, the self-dual measure for $(s,t)\mapsto\psi(st)$.
Let $P$ have trace pairing. In the coordinates
$((p,s),(q,r))\mapsto\left(\begin{smallmatrix}p&q\\r&s\end{smallmatrix}\right)$,
the pairing is the dot product with the last two coordinates of the second argument
interchanged. This interchange is an involution. Its positive Haar modulus has square
one and hence is one. `dx_eq_map` applies transport of self-dual measures and twice
uses the product formula `selfDualPi` to identify $P.dx$ with the image of
$\lambda^{\otimes4}$. Reassociation gives `integral_dx` with $r$ last.

For a Schwartz–Bruhat test $h$, the partial integral

$$
 L(r)=\int_{F^3}\psi(ap+bs)\,h\begin{pmatrix}p&q\\r&s\end{pmatrix}
   \,d\lambda(p)\,d\lambda(s)\,d\lambda(q)
$$

is a Schwartz–Bruhat function by local constancy of the character and the partial
integral construction applied to `lineTest`. The trace against
$\left(\begin{smallmatrix}a&v\\0&b\end{smallmatrix}\right)$ is $ap+bs+vr$.
The Fourier formula from `fourier` and Fubini therefore identify $\widehat h$ on
this line with the one-dimensional positive-sign Fourier transform of $L$ at $v$.
`integral_fourier_eq` applies inversion at zero. Consequently `integral_hat_line`
says that integrating this transform over $v$ with $d\lambda(v)$ gives $L(0)$.

For the change of variable along the same line, `integral_comp_mul_left` uses
linear Haar scaling and the equality of the scalar Haar modulus with the
residue-normalized absolute value. A substitution $v=cu$ for $c\ne0$ contributes
$|c|_F^{-1}$ to an integral in $u$.
