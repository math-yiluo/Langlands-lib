# The classification of marked normalized lifts by their Hodge step

Let \(\varphi\colon R\to\kappa\) be a surjection from a commutative local Artinian
\(\mathbb Q\)-algebra onto a field. Its kernel \(J\) satisfies \(J^2=0\) and
\(\mathfrak m_R J=0\), and \(R/J\) is local. Write \(b\) for
\(\operatorname{Spec}\varphi\). The residue base is presented by an isomorphism
\(i\colon\operatorname{Spec}(R/J)\cong\operatorname{Spec}\kappa\) with
\(b\circ i\) equal to `quotientBaseMap J`. The quotient ring is written with the
instance path of `Ideal.Quotient.mk`, as in `PolarizedWeilMarkedHodgeStep`.

Fix the level \(U\), structure maps of \(\operatorname{Spec}R\) and
\(\operatorname{Spec}\kappa\) to \(\operatorname{Spec}F\) and geometric points
of both, all compatible under \(b\), and an object \(Y\) of the
normalized polarized level groupoid over \(\kappa\). `cmLevelGroupoidPullbackAlong`
reduces level objects from \(R\) to \(\kappa\). A marked lift is a level object
\(X\) over \(R\) together with an isomorphism from its reduction to \(Y\), and
`MarkedClasses` is the type of isomorphism classes of marked lifts. The
reference is an abelian scheme \(B\) over \(R\) with a finite affine cover \(V\),
a dual witness \(W\) of its reduction \(B_0\), and an isomorphism
\(j\colon B_0\cong i^*Y\). A perfect, Hodge-compatible Poincaré tensor family
with the polarization swap and integral marking identities gives the pairing
of the polarization transported to \(B_0\). The codomain `PolarizedHodgeSteps`
is the type of complemented lifts of the Hodge step of \(B\) which are
invariant under the transported action and equal to their annihilator.

## Main declarations

- `cmMarkedHodgeCover` is a finite affine cover of the abelian scheme of a
  level object over \(R\). It exists by quasi-compactness.
- `cmMarkedHodgeMark` is the rational marking of a marked lift in the quotient
  presentation. It applies `polarizedReferenceMarkEquiv` to the rational
  isomorphism `cmLevelUnderlyingMark` underlying the marking.
- `markedCMHodgeStep` sends a marked class to the Hodge step of a
  representative, transported to the reference by its rational marking. On a
  representative it is `polarizedHodgeStepOfResidueMark`. The rational
  multiplier comes from `cmLevelUnderlyingMark_multiple`, and the actions
  intertwine because the marking is a morphism of rational algebra actions.
  The step depends only on the class. An isomorphism of marked lifts composes
  with the markings by `cmLevelUnderlyingMark_comp`, and
  `polarizedReferenceMarkEquiv_comp_iff` carries this to the quotient
  presentation. Then `markedHodgeF1_eq_iff` identifies the two steps.
- `markedCMHodgeStep_rep` computes the step of a class from a representative
  and an arbitrary finite affine cover of it. The result does not depend on
  the cover.
- `markedCMHodgeEquiv` assumes that `fundamentalGroupMap b t s hsq ht hs` is
  surjective. Under this hypothesis `markedCMHodgeStep` is a bijection
  `MarkedClasses ≃ PolarizedHodgeSteps`.

## Proof of bijectivity

Injectivity. Suppose two marked lifts \(X\) and \(X'\) have the same step, and
write \(m_X\) and \(m_{X'}\) for their rational markings in the quotient
presentation. By `markedHodgeF1_eq_iff`, there is a rational isomorphism \(g\)
of the two underlying abelian schemes over \(\operatorname{Spec}R\) whose
restriction to \(\operatorname{Spec}(R/J)\) is \(m_{X'}^{-1}\circ m_X\). Hence
\(g\) restricted to \(\operatorname{Spec}(R/J)\), followed by \(m_{X'}\), is
\(m_X\). `polarizedReferenceMarkEquiv_comp_iff` translates this equation
through the presentation \(i\): the restriction of \(g\) along \(b\) is the
underlying rational comparison of the two residue level markings, which
`cmLevelUnderlyingMark_comp_symm` computes from the marking of \(X\) followed
by the inverse of the marking of \(X'\). Since \(J\) is square-zero, \(b\)
is surjective. `cmLevelPullbackAlong_liftIso` therefore promotes \(g\) to an
isomorphism of level objects over \(R\) whose reduction is that composite of
markings, so it is an isomorphism of marked lifts.

Surjectivity. Let \(L\) be a step. `exists_residueMark_of_polarizedHodgeStep`
realizes \(L\) as the step of a polarized lift \(X\) with a residue marking
\(g\). The marking \(g\) is equivariant and has multiplier \(1\) for the dual
witness `cmMarkedLevelReductionDual`. As an isomorphism of rational algebra
actions, \(g\) and the normalization of \(Y\) give the determinant and dimension
conditions on \(X\), by `harrisTaylorCMArtinianNormalization` and
`determinantDimensionCondition_iff`. With surjective monodromy,
`exists_cmMarkedLiftLevel` gives \(X\) a level structure and a marking whose
underlying rational isomorphism is \(g\). By `markedCMHodgeStep_rep` with the
cover of the realization, the class of this marked lift has step \(L\).

## Sources

The deformation theory follows Kai-Wen Lan, *Arithmetic compactifications of
PEL-type Shimura varieties*, revision of 14 March 2021: Propositions 2.1.6.8 and
2.1.6.9 and Corollaries 2.2.2.2 and 2.2.4.8, printed pp. 136, 144 and 157 (PDF
pp. 164, 172 and 185). The level structure is the one of the moduli problem in
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.1, printed pp. 90–91 (PDF pp. 98–99).
