# Singular evaluation of the compact corrections

In §3 of Arthur, *A stable trace formula III. Proof of the main theorems*,
pp. 28–29 and 38–39, the local functions may be evaluated on geometric
bases, and (3.8) and (3.9) are equalities of orbital functions. This
module derives the corresponding singular evaluations for the two source
maps of `LocalSourceMaps`.

`SourceCentre.arguments E` is the intersection of the geometric
distributions with the annihilator of the common kernel of the rows.
For ordinary rows it includes every geometric distribution. For stable
rows the annihilator is the stable dual. The evaluation `form` pairs
these arguments with central almost compact orbital classes.

To prove `finite_components`, take a representative of the class.
`sourceGeom_support` puts each argument over finitely many semisimple
parameters. `supported_eq_sum` expresses the distribution as a sum
from the individual fibres, and `SourceHeight.slice` forces every term
to vanish outside the height of its parameter. Induction on sums gives
finite support for the original argument. This justifies distributing
the sum over heights in both variables of `form`. Regular evaluations
are among the pairings, so `form_ext` follows from separation in the
orbital quotient.

For any pair of maps satisfying `Realizes`, `Realizes.on_basis` uses
linearity in the argument to characterize the uncorrected class by
evaluation on any basis of `arguments E`. `Realizes.sub_correction`
solves the compact correction identity for that class, and
`Realizes.singular_correction` evaluates it by linearity in the second
variable. `ordinary_correction` expands the correction to the difference
of the endoscopic and invariant theta evaluations. `principal_correction`
uses the single stable correction. These identities apply to every
geometric argument in the respective dual, including singular ones.
