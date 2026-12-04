# Prime-to-residue-characteristic Picard torsion specializes injectively

`regularModelPicardTorsionSpecialization` proves
`RegularModelPicardTorsionSpecializationStatement` for the canonical pullback
along the reduced closed fibre. Dividing two torsion classes with equal
restrictions reduces injectivity to triviality of a torsion class in the
kernel.

The proof uses the proper local argument in `ProperLocalPicardTorsion`.
The reduced closed fibre embeds as a nilpotent closed subscheme of each
positive maximal-ideal thickening. The proof uses a finite affine Čech cover
to trivialize the class on each thickening. In positive residue characteristic,
a power of the residue prime kills the congruence units. In characteristic zero,
global units on the reduced proper fibre lift via their separable minimal
polynomials, and the torsion exponent acts bijectively on the congruence units.
These facts make the kernel trivial on the torsion in question.

Degree-zero stable images lift the restriction of a frame from one sufficiently
high thickening to a global section. The image of its non-generation locus is
closed by properness and misses the closed point, so the section is a frame
everywhere. The proof uses properness over a noetherian local ring, as supplied
by the regular proper model over a discrete valuation ring.

The source is the Stacks Project, *Semistable Reduction*, version `ed88ff78`,
literature ID `stacks-project-ed88ff78-semistable-reduction`, SHA-256
`4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`,
Situation 9.3 (tag 0C61, p. 36) and Lemma 13.4 (tag 0CAE, pp. 49–50).
