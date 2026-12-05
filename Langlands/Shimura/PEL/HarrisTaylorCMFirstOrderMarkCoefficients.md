# Hodge marks of first-order representatives after a coefficient map

Let \(\kappa\) be a field over \(\mathbb Q\) with a structure morphism
\(\operatorname{Spec}\kappa\to\operatorname{Spec}F\) to the spectrum of the CM
field \(F\) (equivalently a field map \(F\to\kappa\)) and a geometric point, and let \(Y\) be an object of the pointed
small-level groupoid of Harris and Taylor over \(\kappa\) at the level \(K\).
For \(k\in\mathbb N\) let \(R_k=\kappa\oplus\kappa^k\) be the split first-order
test ring (`TrivSqZeroExt κ (Fin k → κ)`) with square-zero ideal \(J_k\). Write
\(p_k\colon\operatorname{Spec}\kappa\to\operatorname{Spec}R_k\) for the closed
point (`Spec.map (fstMap κ k)`), \(c_k\) for the structure map
\(\operatorname{Spec}R_k\to\operatorname{Spec}\kappa\) (`Spec.map (constMap κ k)`)
and, for a \(\kappa\)-linear map \(\varphi\colon\kappa^k\to\kappa^l\),
\(t_\varphi\colon\operatorname{Spec}R_l\to\operatorname{Spec}R_k\) for the map
induced by \(\varphi\) (`Spec.map (tangentMap κ φ)`). Let \(B_\kappa\) be the
abelian scheme of the polarized representative of \(Y\) over
\(\operatorname{Spec}\kappa\) (`cmFieldRepresentative`).

A marked first-order representative is an element \(X\) of
`Marked (reduceG k) Y`: an object of the pointed groupoid over \(R_k\) with an
isomorphism of its pointed pullback to the closed point with \(Y\). The module
computes how its marks behave under the pointed pullback along \(t_\varphi\)
(`cmFirstOrderPointedMap`). Its last theorem is the input on marks needed for
the naturality of the graph coordinates in
`HarrisTaylorCMTangentGraphNaturality`.

## Definitions

- `cmFirstOrderResidueMark X` is the rational marking
  \(p_k^*X\cong B_\kappa\) underlying the marking of \(X\): the rational
  abelian-scheme isomorphism `cmPointedRationalMark` of
  `HarrisTaylorCMMarkedLevelComposition` for the closed point and the marking
  `X.2`.
- `cmFirstOrderCoefficientIso φ X` is the rationalization of
  `cmPointedPullbackAbelianIso` for \(t_\varphi\): the comparison of the
  ordinary base change \(t_\varphi^*X\) of the abelian scheme of \(X\) with
  the abelian scheme of the pointed pullback of \(X\) along \(t_\varphi\).

## Theorems

- `cmFirstOrderHodgeMark_eq_reference`: the Hodge mark `cmFirstOrderHodgeMark`
  of `HarrisTaylorCMTangentGraphComparison`, the marking of the reduction of
  \(X\) modulo \(J_k\) by the reduction of the constant reference
  \(c_k^*B_\kappa\), is the image of the residue mark under the bijection
  `polarizedReferenceMarkEquiv`. Its data are \(p_k\), the residue
  presentation `coefficientResidueSchemeIso κ k` and the reference
  identification `constantReductionIso` of \(c_k\) for
  `coefficientQuotient_comp_constant`. This holds by definition (`rfl`).
- `cmFirstOrderHodgeMark_eq`: consequently the Hodge mark is
  `rationalMarkChangeReduction` of the residue mark, moved to the quotient
  presentation, followed by the inverse rationalized reference identification.
  The proof composes the previous identity with
  `polarizedReferenceMarkEquiv_apply` of `PolarizedWeilMarkedScalarCoherence`.
- `exists_cmFirstOrderResidueMark_comp`: the pointed pullback of \(X\) along
  \(t_\varphi\) has a marking \(m\) over \(Y\) such that the base change along
  \(p_l\) of `cmFirstOrderCoefficientIso φ X`, followed by the residue mark of
  the new marked representative, equals the rationalized comparison
  `constantReductionIso` of \(t_\varphi\) and \(p_l\) (for
  \(t_\varphi\circ p_l=p_k\), `fstMap_comp_tangentMap_spec`) followed by the
  residue mark of \(X\). This is `exists_cmPointedMark_comp` of
  `HarrisTaylorCMMarkedLevelComposition` for the factorization
  \(p_k=t_\varphi\circ p_l\) of pointed morphisms
  (`cmFirstOrderPointedPoint_comp_cmFirstOrderPointedMap`).
- `exists_cmFirstOrderHodgeMark_coefficient`: make \(R_l\) an
  \(R_k\)-algebra through \(\varphi\) (`coefficientAlgebra φ`). Then the
  pointed pullback of \(X\) along \(t_\varphi\) has a marking \(m\) over \(Y\)
  such that the reduction modulo \(J_l\) of
  `cmFirstOrderCoefficientIso φ X`, followed by the Hodge mark of the new
  marked representative, equals the direct scalar extension
  `scalarDirectMark` of the Hodge mark of \(X\) (for
  `coefficientAlgebra_preservesIdeal φ`).

## Proof of the last theorem

Take the marking \(m\) of `exists_cmFirstOrderResidueMark_comp`. Its identity of
residue marks is, by `rationalMarkChangeReduction_comp_iff` of
`RationalLiftChangeOfReduction`, equivalent to the same identity after moving
both residue marks to the quotient presentation of \(R_l\). Composing with the
inverse rationalized reference identification for \(l\) turns the right side
into the quotient reference mark of the scalar extension
\(t_\varphi^*X\), marked by `constantReductionIso` followed by the residue mark
of \(X\). By `quotientReferenceMark_coefficient` of
`PolarizedWeilMarkedScalarCoherence`, this is `scalarDirectMark` of the
quotient reference mark of the residue mark of \(X\). Rewriting both Hodge
marks with `cmFirstOrderHodgeMark_eq` and reassociating gives the theorem.

## Sources

The marked fibres follow the small-level moduli classes of Harris and Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*, §III.1,
printed pp. 90–91 (PDF pp. 98–99). The marks compare first-order lifts by
rational isomorphisms of their reductions. The rationalized marking is the
Library's form of the filtered deformation comparison of Lan, *Arithmetic
compactifications of PEL-type Shimura varieties*, 14 March 2021 revision:
Proposition 2.1.6.9, printed p. 136 (PDF p. 164), the criterion that a
morphism of abelian schemes lifts to a square-zero thickening exactly when its
de Rham realization respects the lifted Hodge filtrations, and Corollary
2.2.2.2, printed p. 144 (PDF p. 172), which makes the lifted morphism a group
homomorphism, unique once it is corrected at the identity section.
