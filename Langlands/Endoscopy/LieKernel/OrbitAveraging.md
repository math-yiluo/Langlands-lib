# A density for tests supported in a compact regular set

Let $F$ be a characteristic-zero nonarchimedean local field and $G$ a
connected reductive affine group scheme locally of finite type over $F$.
Use kernel data $P$ for the given character $\psi$ and write
$B=P.\mathrm{pairing}.\mathrm{form}$.
`OrbitAveraging.compact_density` treats a regular semisimple $x$ and a
compact subset $L$ of the regular semisimple locus in $V=\mathfrak g(F)$.
It constructs a locally constant $d_L$ on $V$ with
$$
 P.J(x,\widehat f)=\int_V f(z)d_L(z)\,dP.dx(z)
$$
for every Schwartz–Bruhat function $f$ supported in $L$. The values of this
particular representative outside $L$ have no role in the identity. The
argument derives the formula from `OrbitPhase.uniform_shift`, closedness of
regular orbits and the Fourier formula in `FourierProof.testFourier`.

## Averaging on the left quotient

Write $Q=T_x(F)\backslash G(F)$ for the quotient by the stabilizer and
$\nu=(P.\mathrm{measures}\ x\ h_x).\nu$. The map $o(T_x(F)h)=h^{-1}\cdot x$
is a closed embedding by `isClosed_orbit_of_regular` and
`RationalLie.closedOrbitEmbedding`. In particular compact sets have compact
preimages under $o$. Acting by $g$ on $o(q)$ amounts to translating $q$ on
the right by $g^{-1}$. The right invariance of $\nu$ gives `orbit_invariant`.

Take $K,C$ from the uniform phase shift and equip $K$ with probability Haar
measure $m$. For a Schwartz–Bruhat function $b$, `average_test` gives
$$
 \int_Q b(o(q))\,d\nu(q)
 =\int_Q\int_K b(k\cdot o(q))\,dm(k)\,d\nu(q).
$$
Indeed, the integral over $Q$ is unchanged for each $k$. Fubini applies
because the continuous integrand is supported in the compact product
$K\times o^{-1}(K\cdot\mathrm{supp}(b))$, as seen by applying $k^{-1}$.

## Compact support after averaging

With $\chi(z,y)=\psi(B(z,y))$ put
$$
 A(z,q)=\int_K\chi(z,k\cdot o(q))\,dm(k).
$$
The integrand is jointly locally constant. For a locally constant function
of two variables, fixing the first variable and varying the second in a
compact set gives a common neighborhood of the first variable on which all
those values are unchanged. The lemma `lc_integral` uses this observation to
prove local constancy after integration. In particular $A$ is jointly locally
constant. For $z\in L$ and $o(q)\notin C$, a left translation of $K$
multiplies the integrand by a fixed $c\ne 1$. Left invariance yields
$A(z,q)=c A(z,q)$ and hence $A(z,q)=0$ by `integral_zero_of_shift`.

The lemma `density` applies the averaging identity with the Fourier integral
for $b=\widehat f$. For each $q$ one first interchanges the integrations on
$K$ and $V$, using support in $K\times L$. This gives the integral of
$f(z)A(z,q)$ in $z$. The latter integrand on $V\times Q$ is now supported in
$L\times o^{-1}(C)$ by cancellation. A further application of Fubini is
therefore justified and the $q$ integral can be restricted to $o^{-1}(C)$
wherever $f(z)\ne0$. All these integrability checks use continuity, compact
support and finiteness of the measures on compact sets.

Finally `J_eq` supplies the normalization $\delta_x$ given by
`lieDiscriminantFactor F x`. Thus the representative used is
$$
 d_L(z)=\delta_x\int_{o^{-1}(C)} A(z,q)\,d\nu(q).
$$
It is locally constant by a second application of `lc_integral`. The
auxiliary probability measure only averages translates and leaves both the
specified quotient measure and the self-dual measure unchanged.
