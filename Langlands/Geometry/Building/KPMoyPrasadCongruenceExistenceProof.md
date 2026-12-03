# Existence and uniqueness of the congruence Moy–Prasad comparison

`moyPrasadCongruenceExistence` proves `MoyPrasadCongruenceExistenceStatement`
at arbitrary universe `u`. It treats the integer-shift range in alternative
(2) of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 13.5.1. Write \(K = F^{\mathrm{ur}}\) and let \(r = r_0 + n \le s
\le r_0 + 2n\), with \(0 \le r_0 < 1\) and \(n\) a positive integer.
The base-field part uses the smooth models supplied by
`MoyPrasadModelStatement` and compares them with the models over \(K\)
in the chosen apartment lift.

## Over the maximal unramified field

For any smooth depth-\(t\) model \(Q\), `unramifiedMoyPrasadCongruence`
identifies its level-\(k\) congruence subgroup with the depth-\(t+k\) group.
The level-\(k\) congruence model is smooth by `dilatationStructure`, and
its integral points are that congruence subgroup. Inclusion of integral
points extends the generic identity to a model morphism by
`fixedField_hasSmoothHomExtension` and `smoothHomExtension`. Applying this
in both directions identifies the Lie lattices of smooth models with equal
integral points. Applying it to the congruence model and the chosen
depth-\(t+k\) model identifies the depth-\(t+k\) lattice with \(Q\)'s
level-\(k\) Lie lattice by `congruenceModelLieLattice`. These steps use
KP Proposition 8.5.16, Corollaries 2.10.10–11 and Lemma A.5.13(4).

Take any smooth starting models \(N\) at \(r_0\) and \(M\) at \(s-n\).
The shift identifies their level-\(n\) groups and Lie lattices with
those at depths \(r\) and \(s\). The filtration is decreasing, so
the level-\(2n\) group and lattice of \(N\) lie in the level-\(n\)
group and lattice of \(M\). The inclusion at the starting depths also
gives a model morphism \(M \to N\) over the generic identity.
`truncatedCongruenceLieHom` applies KP Proposition A.5.19 at levels
\(n,2n\), then projects to the quotient by the level-\(n\) Lie
lattice of \(M\), restricted to the numerator lattice. The lemmas
`truncatedCongruenceLieSurjectivity` and `truncatedCongruenceLieKernel`
give surjectivity and show that the kernel is the depth-\(s\) subgroup.

Every choice of data has \(n = \lfloor r \rfloor\) and \(r_0 = r-n\).
Two source models at this same starting depth have equal integral
points, so the generic identity extends to a morphism between them.
By `Hom.congruenceLieHom_naturality`, it carries a class of the original
A.5.19 map to the class represented by the same generic tangent. Both
projected maps then take that tangent to the same class in the common
depth Lie quotient. This gives independence of both starting models.

## Over the base field

At each depth, the selected model over the integers of \(F\) has the
prescribed integral points after unramified base change by
`moyPrasadModel_unramifiedIntegralPoints`. Equality of integral points
of smooth models therefore identifies its base-changed Lie lattice
with the lattice of the chosen model over the integers of \(K\).
`moyPrasadModelCongruence` supplies the group shift over \(F\).
For the Lie shift, the congruence model and the model at the shifted
depth have equal unramified integral points by
`baseChangeUnramified_congruenceModel_integralPoints` and the shift over
\(K\). The proof applies `lieLattice_eq_of_unramified` and
`congruenceModelLieLattice` to identify their lattices over \(F\).

The same projected map on the two starting models over \(F\) is
surjective with the depth-\(s\) kernel. Point extension preserves depth
by `comap_minimalCongruentMoyPrasad_eq`. Tangent extension preserves
and reflects lattice membership by
`baseChangeMap_mem_lieLattice_baseChangeUnramified_iff` and the lattice
identification above. The proof transports
`truncatedCongruenceLieUnramifiedCompatibility` along the group and
lattice identifications to get the square on representatives in
`MoyPrasadHom.Commutes`. The upper map in this square comes from the
base-changed starting models and is the unique specified map over \(K\).
If two maps over \(F\) are compatible with it, then for any input point
the difference of their Lie representatives lands in the depth-\(s\)
lattice over \(K\). Reflection of membership puts that difference in the
depth-\(s\) lattice over \(F\), so the two classes, and hence the maps,
agree.
