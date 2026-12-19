# Regular labelling: proof

The theorem `regularLabelling` proves `RegularLabellingStatement` for every
tame grading `P`, finite unramified quotient `π`, residual map `π₀`,
lattice action `ρ` and set of Levi roots `S`, with all universes of the
statement. Under matching quotient maps and a finite group of datum
automorphisms that contains the Weyl group and the image of `ρ` and has
order prime to the residue characteristic, there is a unique surjective
labelling of the rational regular parameters by the common stable label
space with the prescribed label graph and depth-zero integrality test
(Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §7.1, pp. 1809–1811).

The proof is the reduction `regularLabelling_of_lift` of the module
`Langlands.Endoscopy.Weighted.RegularLabelling` applied to proofs of its
six inputs, each imported from its proof module:

- `TameOperatorStatement`, proved by `tameOperatorStatement`
  (`Langlands.Endoscopy.Weighted.TameOperatorProof`): tame Galois
  automorphisms of the framed tame field correspond to tame operators
  (residue and uniformizer coordinates);
- `TameDescentStatement`, proved by `tameDescent`
  (`Langlands.Endoscopy.Weighted.TameDescentProof`): an element of the
  separable closure whose inertia orbit has size prime to the residue
  characteristic lies in the framed tame field;
- `TameEquivarianceStatement`, proved by `tameEquivariance`
  (`Langlands.Endoscopy.Weighted.TameEquivarianceProof`): the section of
  every tame graded line is equivariant;
- `ToralAlgorithmStatement`, proved by `toralAlgorithm`
  (`Langlands.Endoscopy.Weighted.ToralAlgorithmProof`): the toral
  algorithm attaches a label to a tame orbit;
- `ToralLiftStatement`, proved by `toralLift`
  (`Langlands.Endoscopy.Weighted.ToralLiftProof`): an admissible toral
  label lifts to a representative invariant under the whole semilinear
  stabilizer;
- `StableParameterStatement`, proved by `stableParameter`
  (`Langlands.Endoscopy.Weighted.StableParameterProof`), here specialized
  to the frame `B` and the data `π`, `π₀`, `ρ`, `S`: stable tame regular
  orbits are identified with rational regular parameters, with the
  integrality test.

The five universe-polymorphic inputs are used at the universes of the field
`F`, the residue field `k` and the datum `D` of the statement. No further
argument is needed: the Weyl order conditions, the identification of label
graphs, surjectivity by lifting and uniqueness are all carried out in
`regularLabelling_of_lift`.
