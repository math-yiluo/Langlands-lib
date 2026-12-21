# Translation and multiplication of compact tests

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.4(7)–(9), pp. 944–945, study central translation and
multiplication by a character for ${}^c\phi_{\tilde M}$. The statements
here use fixed measures and coordinates at chosen origins. Let $T$ be a
linear map with the defining compact trace identity. Assume that the
induced traces separate orbital classes.

`CentralData` expresses the spectral inputs of (7)–(8) for an element
represented by $z$ and $z_M$ on the two groups. On each inducing family
there are a lattice element $H$ and a complex scalar $c$. The weights
are invariant under translation by $H$. Translating a test by
$f_z(g)=f(zg)$ multiplies the original weighted character off its poles
by $c/a^H$ at the torus point $a$. The induced trace of a translated
Levi test at the imaginary parameter $\mu$ is the original trace times
$c/\operatorname{phase}_H(\mu)$. In (8), $H$ is the height of the
central element in the inducing coordinates and $c$ is the inverse
central character at the base representation. The inverse on the
argument of `Hecke.TestFunction.leftTranslate` implements this convention.

`MultiplierData` expresses the input of (9) for two locally constant
multipliers. After multiplication, each induced trace is a scalar
multiple of a trace at a possibly different index and parameter.
The original weighted characters, after precomposition by the test
multiplier and rescaling on the other side, match by `Relabels`.
These conditions are the inputs from the local theory of twisted
characters. They permit treating compatible multipliers without requiring
the group-theoretic construction of the twist in this module.

`CompactPhiEquivarianceStatement` gives the two equalities of orbital
classes. For every representative $\phi$ of $T f$, the class of
$\phi_{z_M}$ is $T(f_z)$ under `CentralData`. Under `MultiplierData`,
the class of $\chi_M\phi$ is $T(\chi f)$.
