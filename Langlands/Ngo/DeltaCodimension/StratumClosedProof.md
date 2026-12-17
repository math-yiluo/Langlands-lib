# Relative closedness of root valuation strata

`stratumClosed` proves `StratumClosedStatement` using `stratumDiscriminant`,
`stratumIndex_spec`, `stratumJets`, `geometricJets` and `stratumSpecialization`. Write
$Z$ for the level-$N$ jet image, $D$ for the full discriminant expressed
in the generators $F$, and $\ell$ for the order of the Weyl element.

## The discriminant order

Choose an arc of the nonempty stratum. Its discriminant order $d$ and
the index $e$ satisfy
$$
\ell d = \sum_i m_i, \qquad 2\ell e = \sum_i m_i + \ell c,
$$
where $c$ is the conductor of the Weyl action. Thus $d \leq 2e < N$,
since $\ell$ is positive. The first equality determines $d$ uniquely
and applies over extension fields as well.

To see that $Z$ lies in `orderLocus N D d`, represent any point of $Z$
by a jet over an algebraic closure of its residue field. The coordinate
map into this field has the original prime as kernel. Extend the
generators by `generatorExtension` and lift the jet to an arc by setting
all higher coefficients to zero. The geometric jet criterion puts the
arc in the extended stratum. Its discriminant is nonzero of order $d$.
By `invariantScalarMap_discriminant` and compatibility of the generators,
this series equals the evaluation of $D$ on the lifted arc. Hence
`orderLocus_spec` gives the required inclusion on scheme points.

## Specialization in the order locus

The jet image is constructible, and `orderLocus_spec` gives local
closedness of the order locus. Apply `valuativeClosed`. Take a jet over
a valuation subring $R$ of an algebraically closed field $K$ whose
generic point lies in $Z$ and whose residue point lies in the order
locus. The residue field is algebraically closed by
`LocalGalois.residue_isAlgClosed`. Use compatible generators in both
fields.

Lift the jet over $R$ by zero padding and evaluate $D$ on this one arc.
Evaluation commutes with both coefficient maps, and truncating the two
resulting arcs gives the prescribed jets. The inclusion already proved
and the residue hypothesis give order $d$ on both fibres. The coefficient
of degree $d$ therefore has nonzero residue and is a unit in $R$. Its
inverse maps to the inverse of the generic leading coefficient, giving
`UnitLeadingTerm` for the generic discriminant.

The generic arc belongs to the stratum by the geometric jet criterion.
Specialization now places the residue arc in the stratum with the same
Weyl element and root orders. A second use of the criterion places its
jet in $Z$. This proves relative closedness and local closedness. The
admissibility and rational membership assertions of the jet image
statement supply the other two parts of `Realizes`.
