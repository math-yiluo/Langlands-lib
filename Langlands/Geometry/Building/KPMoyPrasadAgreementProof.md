# Proof of the agreement of the two Moy–Prasad comparisons

This file proves `moyPrasadAgreement : MoyPrasadAgreementStatement`,
Kaletha–Prasad Theorem 13.5.1(3) with the torus agreement of
Proposition B.10.16 (`MinimalCongruentMoyPrasadAgreementStatement`)
as its explicit input. It proves the agreement over
\(K=F^{\mathrm{ur}}\) first. `baseMoyPrasadAgreement_of_unramified`
then deduces the agreement over \(F\). Only these two theorems are
public. The lemmas named below are private to the file.

## Congruence classes under inclusions of models

Let \(n\le m\le 2n\) be congruence levels. Suppose \(X\) is a Lie
representative of the congruence class of a point \(g\) of a smooth
model \(M\), and \(M\) maps to a smooth model \(N\) over a group
homomorphism \(j\). `congruenceClass_map` shows that
`GenericLie.map j X` lies in the level-\(n\) lattice of \(N\) and
represents the class of the image of \(g\). This is the naturality of
the congruence comparison (Proposition A.5.19). `depthComparison_class`
and `truncated_class` show that the truncated comparison
`IntegralModel.truncatedCongruenceLieHom` sends \(g\) to the class of
the same representative. In `depthComparison_class` the comparison is
read through the identifications of the subgroup and the two lattices
with the depth subgroup and depth lattices.

`lieLatticeAt_le_of_points_le` turns an inclusion of congruence
subgroups \(N_m\subseteq M_n\), with \(N\) smooth, into the inclusion
of scaled Lie lattices. The congruence models of \(N\) at level \(m\)
and of \(M\) at level \(n\) have these subgroups as integral points.
The first is smooth by the dilatation structure theorem. The identity
therefore extends to a map between them, and their Lie lattices are
the two scaled lattices.

## Agreement over \(K\)

Let \(D\) be the congruence datum that `IsMoyPrasadCongruenceHom`
provides for the second homomorphism. Its level is \(n\), its starting
depth is \(r_0=r-n<1\), and \(s\le r_0+2n\). `eq_of_factor_points`
reduces the equality to the torus factor and the indivisible root
blocks of \(G(K)_{x,r}\). It writes each point as an ordered product of
such factors (`minimalCongruentMoyPrasad_exists_orderedFactors`).

`eq_of_transported_class` is the common step for all factors. Suppose a
smooth model maps to the source model of \(D\) over \(j\), and
\(X\) represents the class of a point \(z\) at level \(n\). Then
`congruenceClass_map` and `ambientClass` show that \(D\) sends
\(j(z)\) to the class of `GenericLie.map j X`. Any homomorphism with
the same value at \(j(z)\) agrees with the congruence homomorphism
there.

**Root blocks.** `eq_on_rootBlock` takes a smooth closed representative
\(j\) of the root subgroup of an indivisible root \(a\). Its rational
points inject because \(j\) is a closed immersion
(`rationalPoints_map_injective_of_closed`).
`exists_rootCongruenceData` builds a root-block datum \(E\) with the
same level \(n\). Its source and denominator models are the root-block
models of `exists_rootBlockModel` at depths \(r_0\) and \(s-n\). The
deeper congruence subgroup lies in the denominator subgroup by
antitonicity of the root filtration. This gives the lattice bound by
`lieLatticeAt_le_of_points_le`. `rootBlock_source_points` and
`rootBlock_source_hom` extend the inclusion of the source model of
\(E\) to the source model of \(D\). `rootData_hom_class` is the value
of the comparison of \(E\) at a representative.

The product predicate supplies a specified root comparison \(\rho\) for
\(a\), compatible with the product homomorphism. `rootHom_lattice` and
`rootHom_commutes` extract the lattice identity and the compatibility
of \(\rho\) with the comparison of \(E\). `eq_on_rootBlock_of_data`
combines these with `eq_of_transported_class`.
`eq_on_rootBlock_of_rootHom` and `eq_on_rootBlock_of_rep` supply the
datum and the extension.

**Torus.** Since \(n\ge 1\), `one_le_of_data` gives \(1\le r\).
Since \(r_0<1\), `floor_eq_of_data` gives \(\lfloor r\rfloor=n\).
Hence the torus starting depth is \(r_0\) (`torusBase_eq_of_data`) and
\(s\le r+\lfloor r\rfloor\) (`upper_of_data`). The torus integer-shift
model at depth \(r_0\) maps into the source model of \(D\)
(`torus_source_points`). Smooth extension gives the map of models.
`torusHom_class` computes the integer-shift torus comparison at a
representative. `weaklyInducedTorusHom_eq` applies the torus agreement
input with the Library theorems
`IntegralModel.congruenceModelLieLattice` and
`IntegralModel.congruenceLieFunctoriality`. It identifies the weakly
induced torus comparison with the integer-shift comparison, and
`weaklyInducedTorusHom_class` combines the two lemmas.
`eq_on_torus_of_hom` and `eq_on_torus` then conclude as for root
blocks, using the torus clause of the product predicate.

`unramifiedMoyPrasadAgreement` assembles the two cases.

## Agreement over \(F\)

`hom_eq_of_commutes_of_reflects` is a general statement. Two
homomorphisms are equal if both are compatible with one homomorphism
over maps \(f,d\), \(f\) preserves the source subgroups, \(d\) preserves
the depth-\(r\) lattices, and \(d\) reflects the depth-\(s\) lattices.
Indeed, the images of two representatives have equal classes upstairs.
Reflection then puts their difference in the base-field depth-\(s\)
lattice.

Both specifications over \(F\) use the chosen lift
`P.unramifiedApartmentLift`. `chosenLift_lieLattice_eq` shows that at
every depth the lattice of the lift equals the Lie lattice of the base
change of `P.moyPrasadModel`. The two smooth models have the same
integral points, so `IntegralModel.lieLattice_eq_of_integralPoints_eq`
applies. `lift_lie_mem` and `reflects_lieLattice` then use unramified
lattice descent
(`IntegralModel.baseChangeMap_mem_lieLattice_baseChangeUnramified_iff`).
Scalar extension `GenericLie.baseChangeMap` carries the depth-\(r\)
lattice over \(F\) into the depth-\(r\) lattice of the lift. It
reflects membership in the depth-\(s\) lattice.

`agreement_in_lift` extracts the homomorphisms over \(K\) that are
compatible with the two homomorphisms over \(F\). The agreement
over \(K\) equates them. `compatible_commutes` and `compatible_points`
project the compatibility predicate, and `hom_eq_of_compatible`
concludes. `baseMoyPrasadAgreement_of_unramified` specializes
`agreement_in_lift` to the chosen lift.

## Source and route

The agreement over \(K\) follows the last paragraph of the proof of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 13.5.1 (printed pp. 474–476, PDF pp. 505–507). That paragraph
derives part (3) from the naturality of Proposition A.5.19 for the
inclusions \(U_a\to G\) and \(T\to G\), and from the agreement of the
torus comparisons of Propositions B.6.9 and A.5.19 (Proposition
B.10.16). Here the root factors are the indivisible root blocks. Their
models sit at the starting depths of the ambient congruence datum.
For roots \(a\) with \(2a\) a root, `exists_rootBlockModel` takes them
from the Library theorem `multipliableRootBlockModel`.

Over \(F\) the source obtains both isomorphisms from those over \(K\)
by Galois descent. The Library specifies each homomorphism over \(F\)
by a compatibility square with a homomorphism over \(K\) in the chosen
apartment lift. The proof here therefore does not use Galois
cohomology. It uses the uniqueness of a homomorphism compatible with a
given one over \(K\), which holds because scalar extension reflects
the depth-\(s\) lattice. The 1 November 2024 corrections to the book
have no entry for Theorem 13.5.1.
