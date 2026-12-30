# Ordered tests at a Whittaker representative

`OrderedWhittakerStatement` combines the calculation of the regular
coefficient in AGIKMS, [Appendix D.3, Lemma D.3.1 and its proof](https://arxiv.org/abs/2410.13504v3),
pp. 185–188, with the product test used in Appendix D.4, pp. 188–189.
It is a conditional reduction for ordinary endoscopy.

Use a characteristic-zero nonarchimedean local field, an algebraic closure
as in `OrderedCriterionStatement`, and an ordinary context with the same
group \(G\) in the source and quasi-split positions. Use the same kernel
\(P\) in both positions. Write \(Q\) for the kernel on the endoscopic
group \(H\). Impose the root, auxiliary choice, geometry,
compatibility, compact normalization, comparison, orbital Howe and bound
hypotheses of that statement. Assume `LieKernel.RelativeValueUniqueStatement`
for independence of the relative value from choices of diagrams.
Existence on prescribed diagrams will follow from geometry and transport.
Assume also that the pinned torus of the
simply connected cover is affine. The group factor on affine points has
Whittaker normalization with scalar \(\epsilon_T(\psi)/\epsilon_{T'}(\psi)\).
Transport it to rational points and assume the absolute factor conditions
there.

There is one Lie datum \(E\) with the original rows and image and a
common nonzero rescaling of the Lie factor. Near zero the transported
group factor on exponential pairs, multiplied by the Lie discriminant
factor on \(H\), equals the new Lie factor multiplied by the Lie
discriminant factor on \(G\). Geometry, comparison, homogeneity, finiteness
and the cutoff property hold for \(E\).

For a rational vector on the cover in the negative simple root spaces
with all simple pairings equal to one after projection, there is a
rational pinning with simple vectors scaled by half the projected squared
coroot lengths. Use the product projections \(H\to L,R\), differential
identification \(e\), reductivity, normalized kernels, Haar measure and
pairing identities of `OrderedCriterionStatement`. The self-dual measure
transports to the product. The ratio of kernel Weil indices equals the
Fourier transfer factor in these coordinates. The two projected kernels
converge and the three rows have regular representatives.

Impose the same action, right invariance, exponential chart, normalized
orbital matching, packet and coordinate transport conditions as in
`OrderedCriterionStatement`. Use its three germs, orbit dimensions,
contracting square ray, regular slices and product measure with symmetric
nondegenerate product pairing \(\beta\). For the chosen index \(i\), let
\(y\) be its endoscopic Lie element and \(x\) the representative with
index \(\ell\) in its source transversal. The distinguished slice weight
must satisfy \(\Lambda(a_0)=E.\Delta(y,x)\).

Use a diagram for this pair with the scaled pinning and intermediate
element \(x\), together with a factor choice \(c\). Assume the two root
data of the common torus form a root subpairing, with \(c.s_T\) trivial
on precisely the coroots of endoscopic roots. There exist complements to
the two torus Lie algebras with rational root presentations and canonical
quadratic forms \(Q_0,Q_1\). For any common numerator \(\epsilon_S\),
assume

\[
c.I=1,\qquad
\gamma_\psi(Q_0)=\epsilon_S(\psi)/\epsilon_T(\psi),\qquad
\gamma_\psi(Q_1)=\epsilon_S(\psi)/\epsilon_{T'}(\psi).
\]

Then the Fourier transfer factor times \(\Lambda(a_0)\) is one, and the
ordered `TensorTests` hold. There are `WeilData` for the source pairing
and \(\beta\) with these same canonical forms and epsilon functions.
They satisfy the two Kottwitz identities and give \(E.\Delta(y,x)\) as
the normalized nilpotent factor at pairing one. The existence of the
diagram and slice data, the first-factor identity and the two index
identities are inputs here.
