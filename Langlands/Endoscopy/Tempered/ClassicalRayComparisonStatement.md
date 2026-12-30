# The classical Fourier factor on a Whittaker ray

`Langlands.Endoscopy.Tempered.ClassicalRayComparisonStatement` combines
the classical trace form computation of AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 189–195, with the transfer normalization used in D.3–D.4,
pp. 185–189. It isolates the scalar that is left before evaluating
the splitting invariant on a Kostant section.

Let \(F\) be a \(p\)-adic field with the indicated local field topology,
\(\psi\) a unitary additive character and \(\tau\) a self-dual Haar
measure for \(\psi\). Let \(P,Q\) be Lie kernels for affine locally
finite type group schemes \(G,H\) over \(F\), with this same character.
Assume linear isometries from the two rational Lie spaces with their
kernel pairings to the source form and the orthogonal sum of the two
target forms in `ClassicalTriple`. This covers its split, symplectic,
even orthogonal, empty-factor and unitary cases.

Take actions \(\sigma,\sigma_1,\sigma_2\) as in `TorusAction` for
the three corresponding Cartan spaces \(C,C_1,C_2\). Write \(t(C,\sigma)\)
for `spectralTate` at \((\psi,\tau)\). It is the product of the Tate
epsilon factors at \(1/2\) for the trivial character and the Hilbert
character of \(C.a\), raised to the dimensions of the \(+1\) and
\(-1\) eigenspaces respectively. Put
\[
 \varepsilon=\frac{t(C,\sigma)}{t(C_1,\sigma_1)t(C_2,\sigma_2)}.
\]

There are numerical `WeilData` for the actual kernel pairings satisfying
both `Kottwitz` identities. Their \(\Delta_w,\Delta_s,\Delta_{\rm opp}\)
are \(\varepsilon,1,1\). At \(\psi\), the two torus epsilon functions
give the displayed numerator and denominator, and the common epsilon
function equals the target one. The two root forms \(Q,Q'\) equal
their respective \(q,q'\), with `OppositeIsotropic` on \(Q'\).
In particular \((P.\mathrm{gamma}/Q.\mathrm{gamma})\varepsilon=1\).
These data concern the numerical comparison of the forms. They make
no identification of their common space with a particular regular
centralizer.

For the Lie value take an ultrametric normed algebraic closure with
continuous structure map, connected reductive \(G,H\), an ordinary
context with \(G\) also on the quasi-split side and group factor data
`B`. Assume Whittaker normalization of the group factor \(\Delta\)
for the given pinning, residue-normalized absolute value and this
\(\varepsilon\). Take homogeneous ordinary Lie data \(E\). Near zero
in the target Lie algebra, for all matching row points \(y,x\) and
all corresponding exponentials \(h,g\), require
\(\Delta(h,g)d_H(y)=E.\Delta(y,x)d_G(x)\), with `lieDiscriminantFactor`
on each side. For any matching row pair and diagram \(d\) with
\(d.z=x\) and `B.AuxiliaryOn d`, let \(I\) be the first factor of
the choice `c` on that diagram. Then
\[
 E.\Delta(y,x)=\frac{\Delta_w}{\Delta_{\rm opp}}I,\qquad
 \frac{P.\mathrm{gamma}}{Q.\mathrm{gamma}}E.\Delta(y,x)=I.
\]
Both identities specialize to \(I=1\) when that first factor is trivial.
