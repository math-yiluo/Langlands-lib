# Local period bases in complex abelian families

`ComplexPeriodFamiliesStatement` concerns an actual abelian scheme over
a smooth, separated, quasi-compact complex base. Its fiber at a complex
point is obtained by the abelian-scheme base change along that point. All
points carry the canonical scheme-point topology via
`rationalSchemeTopology`, which is the identity-test presentation of
`schemePointTopology`.

The statement asks for a path-connected open neighborhood of any point with
one integral period basis for each fiber, using the same index set.
These bases are bases of the kernels of the supplied normalized
exponentials. Their real extensions express multiplication by `i` as
real matrices. The matrices are continuous in the base point. The
matrix of any endomorphism of the family in the integral period bases
is continuous in its discrete integral matrix space. For each positive
order `n`, exponentiating a basis period divided by `n` gives a
continuous section of the total space on that same neighborhood.
These points are defined from the actual finite Tate sections.

The relative analytic exponential and its étale period kernel are
described in A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I,
Exposé IX, §13.1.1–13.1.5. For a proper smooth commutative analytic
group with connected fibers, the kernel is a local system of
integral lattices. Extend a local basis by real scalars to obtain
coordinates on the underlying real Lie bundle. In those coordinates
its complex structure varies continuously, and functoriality acts by
constant integral matrices on a connected neighborhood. Division and
the relative exponential give the stated torsion sections. The Lean
statement uses these consequences on the actual algebraic fibers with
their canonical point topologies.

Literature ID `grothendieck-1972-sga7-i-expose-ix-section-13-transcription`,
SHA-256 `cd4e5483a255063eae77f6d183ff42a6a8c61dfcdaa2695e9cd4f62d510d59b2`.
[French transcription](https://grothendiecksga.com/read/sga7/fr/9-13.html)
