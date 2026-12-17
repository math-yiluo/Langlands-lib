# Frobenius on the geometric stalk in each degree

`Conjugate f g` means that some isomorphism intertwines the endomorphisms
\(f\) and \(g\). The relation is symmetric and transitive, and functors
preserve it. In particular, an isomorphism of invertible algebras for the
identity functor gives conjugacy of their structure automorphisms.

## From compact cohomology to a stalk

`compactHomologyConjugate` applies homology in degree \(i\) to the
isomorphism `modelComparison` of the module `CompactFrobeniusModel`. The operator on the compact
cohomology of the unit is `compactUnitMap` by the formula for the Frobenius of
`weilCompactCohomology`. Naturality of Frobenius makes the isomorphism an
intertwiner. The resulting second operator acts on the homology of a
geometrically base changed stalk.

## Computing the action on sections

The stalk calculation uses the coherence identities underlying
`WeilConjectures.TraceFormula.BaseChange.StalkTrace`. For an automorphism
\(e\) of the model, a geometric point \(x\) with \(e x=x\sigma\), and a
compatible Frobenius iterate, `stalkComparisonAux` compares two procedures.
One can take homology first and form the Weil stalk using \(\sigma\), or
one can base change, take the stalk at the induced fixed point, and then
take homology.

The proof expands the structure map of homology using the isomorphism
commuting homology with derived pullback. It transports along the underlying
object equality for homology. The identity `galoisFrobeniusAux_eq_conj`
then gives a conjugation using the composition laws for ordinary and derived
pullbacks and their homology comparisons. The formula for the Frobenius of
the base changed stalk identifies the remaining endomorphism. This retains
the isomorphisms that would disappear on taking traces.

`stalkSectionsComparison` uses the identity automorphism and exponent one.
The isomorphism `homologyFunctorOfIdIso` identifies the homology Weil sheaf
with the identity structure on the homology module. An arbitrary isomorphism
of that module with \(M\) can be included before taking the stalk. For this
identity structure `stalk_sections` uses the formula
`comp_stalkFrobeniusOfId_eq_upperStarSectionMap` and the unit component of
the pullback isomorphism on a separably closed field. It gives an operator
\(g\) on \(x^*M\) conjugate to the homology operator above, with
\(g\circ v=\sigma^*v\) for every section \(v:\mathbf 1\to x^*M\). Here
pullback of sections includes the unit comparison and the transport along
\(x\sigma=x\). This characterization lets the comparison pass to adic
sections for an isomorphic model \(M\).
