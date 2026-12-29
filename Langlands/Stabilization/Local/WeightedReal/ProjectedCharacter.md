# Projected height localization of a twisted induced weighted character

`ProjectedCharacterStatement` gives a sufficient criterion for the fixed-height
extension in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.1.2, pp. 468–471. It is derived for normalized Hilbert induction in
coordinates on the group, with an affine choice of origin for the twisted height.

Let $A$ be the Euclidean height space and $p:A\to B$ a real linear projection
map (surjectivity is unnecessary). The height $H$ on the group is additive and
vanishes on the zero group. On the split component it is $p\circ Y$ in
exponential coordinates. Both heights use the same offset $o$, so that
$H'=H+o$ is smooth and $p'=p+o$. The inducing exponents satisfy

$$
\nu(v+u)(t)-\nu(v)(t)=2\pi i\langle u,Y(t)\rangle.
$$

Use the common compact picture at zero, via the isometries $e_v$. The twist
operators $T_v$ transform sections with the same automorphism, character and
coefficient operator, and the inverse automorphism preserves the compact group
by inclusion. Let $\ell_i$ be a separating family of continuous linear maps
out of the common picture. Each target carries chamber maps $N_i$ satisfying
rank-one transitions, with one chamber constant in the parameter for each $i$.
Use `continuedWeight` at $x_0+x(v)$ with the given two root factors on a subset
of the root set. Here $x$ is real linear and for every root $\alpha$,
$x(u)(\alpha|_{\mathfrak a})=\langle u,q(\alpha)\rangle$ in the restricted-root
coordinates, with $p(q(\alpha))=0$.

Assume a complex-linear map $J$ from smooth compact tests to Schwartz functions
on $A$, continuous in the test at each frequency. For each $v,f$ assume a
trace-class operator $Z$ of trace $J(f)(v)$. On each vector $y$, the component
$\ell_i e_v Z y$ must equal the indicated weight applied to
$\ell_i e_v\pi_v(f)T_v y$, with the integrated normalized action for the given
Haar measure. These equations allow an unbounded weight on the full picture.
The criterion assumes the trace witnesses and spectral regularity. It does not
establish convergence of the chamber limits or identify the chamber maps with
particular intertwiners.

For an ambient covector $\xi$ in radians, choose $u$ with
$2\pi\langle u,X\rangle=\xi(pX)$. The shift $x(u)$ kills the restricted roots,
so the chamber weights are unchanged. The change of induced action then gives
`HeightModulation`, with constant $c=\exp(i\xi(o))$ and spectral translation
$v\mapsto v+u$. The negative-exponent Fourier coefficient at $X$ is continuous
in the test. Multiplication by any smooth $b\circ H'$ scales that coefficient
by $b(p'X)$, and the image under $p'$ of the coefficient's closed support lies
in $H'(\operatorname{supp} f)$, using closed support also for $f$.

At every $X$ the coefficient extends uniquely to a continuous complex-linear
functional on almost compact tests in the cutoff topology. Evaluating on a
compact height cutoff of such a test gives the extended value times $b(p'X)$.
