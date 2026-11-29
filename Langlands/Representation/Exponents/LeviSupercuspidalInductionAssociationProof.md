# Finite length and association for represented supercuspidal induction

`leviSupercuspidalInductionAssociation` proves
`LeviSupercuspidalInductionAssociationStatement` for arbitrary represented
parabolics. It gives finite length of normalized induction of an irreducible
supercuspidal representation and the equivalence of association of the
inducing data, existence of a nonzero intertwiner, equality of the
Jordan–Hölder factors with multiplicities, and existence of a common
irreducible subquotient.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, VI.5.4, Theorem and proof, printed pp.173–175 /
PDF pp.179–181. The registered source is
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
The Lean statement takes the finite-length and equivalence assertions of
the theorem.

1. `leviSupercuspidalInductionFiniteLength_of_geometricLemma` uses the
   represented geometric lemma and VI.5.2 to control the Jacquet modules
   of the induction. The cuspidal embedding corollary and Jacquet
   exactness detect every irreducible subquotient by a Jacquet functor
   along a parabolic whose Levi is conjugate to the inducing Levi.
   Choosing one parabolic per relevant conjugacy class gives a finite
   family. The lengths of its Jacquet modules give a finite bound, from
   which the exact-functor length argument constructs a composition series.
2. `leviSupercuspidalAssociationHom_of_filtration` takes the filtration of
   VI.5.3(iii). The same-Levi normalizer calculation identifies the grade
   indexed by the inverse conjugating point's double coset with the
   target inducing representation. Jacquet–Cartan data prove admissibility
   of the inducing representation, and admissibility passes from the
   grades to the Jacquet module. Compact coefficients on the norm kernel
   and the finite index of its join with the center give a quotient
   realizing the chosen constituent. Frobenius reciprocity produces the
   nonzero intertwiner.
3. `leviSupercuspidalAssociationFactors_of_sameLevi` transports the data
   by the association conjugation and reduces equality of factors to the
   case of one Levi embedding and one inducing representation.
   `leviSupercuspidalSameLeviFactors_of_inputs` joins the two parabolics
   by a gallery for the restricted roots of the split component. At each
   wall, the comparison in the intervening Levi uses the two possible
   parabolic ranges, the Jacquet filtrations and nonzero intertwiners.
   Exact induction carries the equality of factors back to the original
   group.
4. For a common irreducible subquotient, `leviCommonConstituentAssociation_of_geometricLemma`
   extracts supercuspidal data from a Jacquet module of that subquotient.
   By the geometric lemma and VI.5.2, those data are associated to each
   of the inducing data. Composing the conjugations and coefficient
   equivalences gives association.

`leviSupercuspidalInductionAssociation_of_inputs` assembles finite length
and the implications. A nonzero intertwiner has an image with an
irreducible subquotient common to both inductions. Equal composition
factors give a common factor because the induction is nonzero.
