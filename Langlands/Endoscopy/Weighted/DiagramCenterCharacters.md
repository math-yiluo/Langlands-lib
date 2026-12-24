# The full center under the endoscopic torus quotient

The central cocycle in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §§1.10–1.11 and §2.1, must also have central image
under the quotient of reference tori. Compare the central translations
in §2.5, pp. 124–125. The condition `DiagramReference.MapsCenter`
in [the pinning correction](DiagramPinnedOrigin.md) concerns individual
geometric points and includes torsion.

`HasRootNorms` uses the root formula for the first endoscopic group in
Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales
orbitales*, May 2006 manuscript, §3.3, p. 27, applied to the Levi.
Each endoscopic root pulls back along $\xi$ to $N(\alpha)$ or
$2N(\alpha)$ for a root $\alpha$ of the original Levi. The second
possibility allows for type 2. `orbitNorm` sums the pullbacks by
the twist over the minimal period. The opposite choice of generator
of this cyclic action gives the same sum. Only the inclusion given by
the root formula is assumed here. The conditions selecting which roots
occur in the endoscopic group are unnecessary for this argument.

`preservesRootLattice_of_norms` proves the integral lattice inclusion.
The square for the torus and group automorphisms gives a bijection
on the actual roots by `IsCentralIsogeny.roots_bijOn_of_torusRestriction`.
Every summand of a norm therefore lies in the source root system,
and the sum and its double belong to the additive subgroup it generates.

`central_of_root_lattice` works over an algebraically closed field.
For a central point, the inner automorphism is the identity on all
rational points. Smoothness and density imply equality as morphisms,
so the point is in the scheme center. `splitRootKernelCenter` expresses
this by triviality of all root characters. Evaluation on this point
is then trivial on the integral root lattice by closure under addition
and negation. Pulling back each target root proves that the image is
central by the same root criterion.

`mapsCenter_of_root_lattice` applies this argument after scalar extension
to the separable closure of the characteristic-zero local field. An
ambient central point in the reference torus is central in the Levi by
injectivity of its inclusion. The coefficient point equivalences carry
this statement and its endoscopic counterpart through base change.
`mapsCenter_of_norms` combines the two steps to give `MapsCenter` for
the Levi inclusion under `HasRootNorms`.
