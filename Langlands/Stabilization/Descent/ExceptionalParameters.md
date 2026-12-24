# Exceptional stable parameters and their localization fibres

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.2, pp. 379–382, constructs the particular triplets. In
`Triplet.Particular` the cocycle is trivial. Over a finite extension the
group is split, simply connected and pinned. We compare the group over the
base field with its restriction of scalars and allow translation from the
chosen rational origin to the marked point. The displayed identity of
isomorphisms says that conjugation by this point gives the restricted pinned
automorphism. `ParticularDiagram` checks the simple root pairings up to
numbering and the order on the roots. The involutions have types $D_{n+1}$
for $n\geq3$, $A_{2n-1}$ for $n\geq2$, or $E_6$. The $A_3$ alternative
of case (2) is included in the second family. Triality has type $D_4$.

In vol. 2, VII.3.3, p. 790, the exceptional locus for such a triplet
consists of parameters represented by $(\mu,\bar\omega)$ with $\mu$ in
the image of $Z(\tilde G)^{\Gamma_F}$. `FixedOrigin` uses the image
of the twisted centre under $e\mapsto[1,e]$ and tests Galois invariance
there. This expresses the source condition in the pinned coordinates by
the equivariant injection recalled on p. 790 from III.6.2(4). A raw
cocycle can represent the trivial class without being pointwise trivial.
`centralClasses` takes the image in the quotient `Stab`. `exceptionalV`
uses the product of the local conditions of VII.3.5, p. 792. Both loci
are empty outside the particular case.

`CentreCompatibility` makes explicit the coordinate facts needed in this
argument. Globally and locally, the twisted centre is finite, its image
is fixed by the Weyl group, and $W(\mu)=W^{\theta^*}$ there. The maps on
torus parameters are injective and preserve these images. Each global
exceptional parameter lies over some stable class at $V$. This last
hypothesis is the consequence used here of the rational realization in
III.6.2(3) and its localization. The statement does not construct the
pinned coordinates or prove these geometric facts.

`ExceptionalParametersStatement` asserts finiteness of both loci, preservation
under localization, and uniqueness in the **whole** localization fibre of
each global exceptional parameter. With the two sums of VII.1.12(i),(ii),
pp. 772–774, equality of the endoscopic and invariant coefficients away
from the global exceptional locus gives VI.5.4 away from the local locus
(VII.3.5(ii), pp. 792–793). Adding `ExceptionalVI54Statement` gives
VII.1.10(i) everywhere (VII.3.6, pp. 793–794). This is the summation
step. Equality at nonexceptional global parameters is a premise. Each
parameter enters the localization sums once, with the transfer factors and
endoscopic weights already included in `AE`.

`ExceptionalVI54Statement` restricts VI.5.4 to the classes whose parameters
belong to `exceptionalV`. The spectral stabilization of the twisted trace
formula supplies this premise in X.8.5, p. 1247, equation (1) and its proof.
The equality is written with the endoscopic coefficient on the left, as in
`VI54Statement`. The implication in VII.3.6 uses this input only for the
class over which the exceptional global parameter lies.
