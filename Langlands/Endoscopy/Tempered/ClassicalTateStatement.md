# Central Tate factors in classical Fourier transfer

`Langlands.Endoscopy.Tempered.ClassicalTateStatement` combines two calculations
from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5.
It applies the quadratic epsilon formula on p. 190 to the Cartan and
endoscopic patterns on pp. 191–195. The result concerns the products on
the indicated one-dimensional constituents over a finite extension of
$\mathbf Q_p$ (`PadicField.{0} p`).

Let $\psi$ be a nontrivial unitary additive character and use the same
self-dual additive measure $\mu$ throughout. `LocalClassField.hilbertQuasicharacter`
realizes $\chi_b(x)=(b,x)_F$ as a continuous homomorphism into complex units.
The homomorphism is trivial on the open subgroup of squares, which gives
continuity at the identity. Write $E(b)$ for `langlandsEpsilonAtSelfDual`
at $s=1/2$ for $\chi_b,\psi,\mu$.
For `CartanLines` data $C=(t,q,m,a)$, `CartanLines.tateProduct` is
$$
P(C)=E(1)^t E(a)^{q+m}.
$$
A middle line has coefficient $a/2$ on the quadratic form side and contributes
the same character $\chi_a$ as a line of coefficient $a$ on the lattice side.

The first assertion identifies $P(C)$ with `epsilonProduct`, namely
$(\gamma(\psi)/\gamma(a\psi))^{q+m}$ in the one-dimensional Weil index
convention. The second asserts
$$
\texttt{fourierTransferFactor}(\psi,\beta,\beta')
\frac{P(C)}{P(C_1)P(C_2)}=1.
$$
Here `CartanLines.Endoscopic C C₁ C₂` specifies the allowed patterns.
The two finite-dimensional topological vector spaces come with additive
homeomorphisms to the indicated coordinate spaces. Under these maps the
half diagonals of the bilinear forms must equal the weighted sums of squares
for $C$ and $C_1\oplus C_2$, with arbitrary numbers of hyperbolic pairs as
in `ClassicalWeilStatement`. Constructing the coordinates on Lie algebras
and identifying the associated lattice constituents are separate steps.
