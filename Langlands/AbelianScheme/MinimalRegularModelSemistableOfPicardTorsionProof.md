# Semistability of a pointed minimal regular model with full Picard torsion

`minimalRegularModelSemistableOfPicardTorsion` proves
`MinimalRegularModelSemistableOfPicardTorsionStatement`. It applies the
Artin–Winters reduction `regularModelArtinWintersReduction` to proofs of its
eight hypotheses:

- `numericalTypeEntryBound` and `numericalTypePicardGraphBound` for the
  numerical type;
- `regularModelNumericalData`, which constructs the numerical type of the closed
  fibre and uses `minimalRegularModelNoMinusOneComponent` for its minimality;
- `regularModelPicardTorsionSequence` for the torsion exact sequence;
- `regularModelPicardTorsionSpecialization` for specialization of prime-to-`p`
  torsion;
- `regularModelClosedFibreGenusBounds`, which uses
  `curveGeometricGenusComponents`;
- `curvePicardTorsionBound` and `curvePicardGeometricEquality` for proper curves
  over a field.

The intersection pairing on the closed fibre, with its actual component
multiplicities, constant fields and genera, gives the numerical type. Its genus
equals the generic genus by constancy of Euler characteristic and the formula for
a sum of Cartier divisors. The rational point supplies a multiplicity-one
component of constant-field degree one. The exclusion of numerically exceptional
components supplies minimality of the numerical type.

The inequality `768 * g < ℓ` makes the multiplicities and nonzero intersection
entries prime to `ℓ`. The numerical Picard rank is therefore at most the cycle
rank `t` of the intersection graph. The torsion exact sequence for the model and
its generic fibre, together with specialization into the reduced closed fibre,
gives `2g ≤ ρ + t`. Here `ρ` is the Picard torsion rank of the reduced closed
fibre. It satisfies `ρ ≤ h + q`, where `h` and `q` are the reduced arithmetic
genus and geometric genus. The closed-fibre genus comparison gives
`t + q ≤ h ≤ g`. These inequalities force equality throughout.

The sharp genus comparison makes the closed fibre geometrically reduced and all
reduced components smooth. It uses the intersection equalities in an order rooted
at the distinguished component. A last component with an inseparable constant
field would have genus zero and a unique neighbour meeting it in degree the
degree of its constants. The intersection row would then give a numerically
exceptional component. The sharp Picard comparison makes the singularities of the
geometric closed fibre multicross. At each one, a smooth component with a locally
principal ideal restricts the multicross ring to two branches. The geometric
closed-fibre criterion then gives semistability over the discrete valuation ring.

## Sources

- The Stacks Project, *Semistable Reduction*, version ed88ff78,
  Sections 2–7 (pp. 2–33), especially Lemma 7.3 and Proposition 7.4
  (0C9W and 0C9X, pp. 31–33), Sections 9–13 (pp. 35–50), especially
  Lemmas 11.5–11.10 and 13.3–13.4 (0CAD and 0CAE, pp. 49–50),
  and Sections 16–17 (0CEG and 0CEI, pp. 55–58).
  [Section 16](https://stacks.math.columbia.edu/tag/0CEG)
  [Section 17](https://stacks.math.columbia.edu/tag/0CEI)
- The Stacks Project, *Algebraic Curves*, version ed88ff78,
  Proposition 17.3 (0C20, pp. 37–38), Section 18 (0CE0,
  pp. 38–40), the multicross ring of equation (16.0.1) (0C1U, p. 34),
  Definition 16.2 (0C1W, p. 34) and Lemma 16.4 (0CDZ, p. 35).
  [Proposition 17.3](https://stacks.math.columbia.edu/tag/0C20)
- M. Artin and G. Winters, *Degenerate fibres and stable reduction
  of curves*, Topology 10 (1971), pp. 373–383, Theorem 2.8 and
  Proposition 2.9 (p. 382). The original assumes an algebraically
  closed residue field. The explicit bound `768 * g < ℓ` and the
  argument over an arbitrary residue field follow the Stacks treatment
  above.
