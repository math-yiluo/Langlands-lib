# Change of basis for local parameter tests

`ParameterConjugationStatement` concerns the homomorphisms `LHom` and
`AHom` of `Langlands.Endoscopy.Parameter.LocalGL` before imposing any
admissibility conditions. For either source, suppose a fixed
$g\in\mathrm{GL}_N(\mathbf C)$ satisfies $g\rho(x)=\rho'(x)g$ for every
$x$. Each of semisimplicity on the Weil group, continuity there,
algebraicity on the indicated special linear factors, and compactness of
the closure of the Weil image is then asserted to hold for $\rho$ if and
only if it holds for $\rho'$. The statement also gives the combined tests
`IsL`, `IsRepresentation` and `IsA` in their respective cases. There is
no assumption of boundedness in `IsL` or `IsRepresentation`.

This is the change of coordinates implicit in using equivalence classes
in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.5, pp. 19–20.
Conjugation transports annihilating polynomials of the Weil operators
and is a homeomorphism on the matrix group. Each entry of a conjugate
is a fixed complex linear combination of entries, preserving the joint
polynomial test on the two special linear factors. The result is stated
for arbitrary groups $W$ with topology, so it applies also to the real
Weil group with the trivial Deligne factor.
