# The tangent-fibre comparison with polarized equivariant forms

`cmTangentFormsStatement` proves `CMTangentFormsStatement` of
`HarrisTaylorCMTangentFormsStatement`. Like the target, it takes the geometric
prerequisite statements of that module as arguments: the pullback-tensor
statements `preservation`, `composition`, `unitCoherence`, `associativity`,
`comparison` and `symmetry`, the Picard-zero statements `stability`, `square`
and `universality`, `dualityNaturality`, `polarizationStability`,
`compatibility`, the adelic comparison `h` and the torsion statement `htor`.

The proved statement assumes the published division hypothesis (every nonzero
element of \(A\) is a unit) and the signature hypothesis
`3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished`. Under these hypotheses, for every small
level \(U\), every field \(\kappa\) with a map
\(\beta\colon\operatorname{Spec}\kappa\to\operatorname{Spec}F\) and every class
\(x\) of the small-level class presheaf over \(\operatorname{Spec}\kappa\), it
provides a rational action \(B\) over \(\operatorname{Spec}\kappa\). The action
satisfies the determinant and dimension condition
`HarrisTaylorCMDeterminantDimensionCondition`, its action class is the
forgetful image of \(x\), and there are equivalences from the tangent fibres at
\(\kappa\oplus\kappa^k\) to the Rosati-balanced symmetric \(\kappa^k\)-valued
forms on the Lie covectors \(\operatorname{Hom}_\kappa(\operatorname{Lie}B,\kappa)\)
of \(B\). These equivalences are natural in every
\(\kappa\)-linear coefficient map \(\kappa^k\to\kappa^l\).

## Proof

The proof is one application:

```
cmTangentFormsStatement_of_marked … (cmMarkedTangentFormsStatement …)
```

- `cmTangentFormsStatement_of_marked` of `HarrisTaylorCMMarkedFormsReduction`
  reduces the statement to `CMMarkedTangentFormsStatement`, the same
  classification for the marked first-order lifts of a pointed residue
  representative. It chooses the representative \(X\) of \(x\) in the pointed
  groupoid for the algebraic closure of \(\kappa\), takes \(B\) to be its
  representative action, and identifies the tangent fibres with the marked
  classes naturally in the coefficient maps.
- `cmMarkedTangentFormsStatement` of `HarrisTaylorCMMarkedTangentForms` proves
  the marked classification. Small-level rigidity makes the automorphisms of
  \(X\) trivial. The marked classes at \(\kappa\oplus\kappa^k\) are identified
  with the polarized graph parameters of the constant reference
  (`HarrisTaylorCMTangentGraphComparison`), coefficient maps act on them by
  `mapGraphCoefficients` (`HarrisTaylorCMTangentGraphNaturality`), and testing
  every coordinate turns the graph parameters into Rosati-balanced symmetric
  forms on the Hodge step. Evaluation at the identity identifies the Hodge
  step with the Lie covectors, compatibly with the action.

## Sources

The level is the small-level class construction of Harris and Taylor, *The
Geometry and Cohomology of Some Simple Shimura Varieties*, §III.1, printed
pp. 90–91 (PDF pp. 98–99): connected pointed moduli, objects up to isogeny,
and level structures. A level structure for the level subgroup \(U\) is a right
\(U\)-orbit of Weil-compatible adelic frames that is fixed by the étale
fundamental group \(\pi_1(S,s)\)
(`Langlands.AbelianScheme.Tate.WeilAdelicLevel`, the fixed points
`Langlands.Shimura.PEL.InvariantOrbit` of the monodromy action on right
orbits). The marked comparison carries this fixed orbit across the
square-zero thickening.

The deformation inputs follow Lan, *Arithmetic compactifications of PEL-type
Shimura varieties*, 14 March 2021 revision:

- Proposition 2.1.6.8, printed p. 136 (PDF p. 164): lifts of an abelian scheme
  over a square-zero thickening correspond to lifts of its Hodge filtration.
  This is the origin of the Hodge steps and graph parameters of the marked
  classes.
- Proposition 2.1.6.9, printed p. 136 (PDF p. 164), and Corollary 2.2.2.2,
  printed p. 144 (PDF p. 172): a morphism lifts exactly when its de Rham
  realization respects the lifted filtrations, and the lift becomes the unique
  group homomorphism after correction at the identity. The rationalized
  residue markings are the Library's form of this filtered comparison.
- Corollary 2.2.4.8, printed pp. 157–158 (PDF pp. 185–186): a polarization and
  endomorphisms lift together exactly when the filtration is totally isotropic
  and invariant under the action.
- Corollary 2.2.4.10 with the relations (2.2.4.11), printed p. 159 (PDF
  p. 187): after the polarization identifies the two Lie factors, the lifts are
  governed by symmetric elements annihilated by the action relations. These
  are the symmetry and Rosati-balance conditions on the forms.
