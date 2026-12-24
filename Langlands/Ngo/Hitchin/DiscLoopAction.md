# The framed action in loop coordinates

The comparison concerns the action on the local factors in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§3.3 and 4.15.1.
It is derived by evaluating the three framed modifications on a puncture
and comparing twists before taking Grassmannian classes.

Let the disc with coefficients in $A$ map to the curve family, with its
puncture mapping to the open complement. For a reference pair $P$,
`DiscLoop.Coordinates` consists of isomorphisms of the two groups on the
disc to the groups of a loop presentation, and a puncture point of the
open reference torsor. On tests over the puncture the chosen homomorphism
of group schemes over the power series ring must give the stabilizer evaluation at this point. The
equation is written on inverse elements for left torsors. These coordinates
are data at the reference, independent of the pair and Picard modifications.

`Coordinates.pair` and `Coordinates.picard` give the framed loop torsors,
using also a section of the open Picard reference torsor for the latter.
`frameLaw` proves the integral frame law on the restriction of a global
pair realizing a modification. Commutation follows by base change.
The puncture equation follows from `realized_action` since the modification
has the same field at its transported frame as the reference pair.

Take a framed triple satisfying `DiscProduct.PunctureFormula`, as supplied
by `gerbeActionAt_apply` in the regular gerbe setting. The original groups
are assumed affine. In `act_val`, assume the groups over the power series ring affine
with the acting group flat, existence of twists and stability of the given locus.
Then, if the class of the input pair belongs to the locus, the Picard
action on it has underlying Grassmannian class equal to that of the output.
The proof takes the pullback of the global twist as the quotient and uses
`FrameLaw.act_val_of_maps` with the three comparison maps of the triple.

For a Springer datum with separated target and the reference section fixed,
`twistSection` takes a Springer section on the input, transports it through
the inverse of the input comparison, descends it and transports it to the
output. This only needs flatness of the acting group over the power series ring in addition to
the original affineness assumptions. Under the hypotheses of `act_val`,
commutativity and local finite presentation of the acting group over the power series ring, and
extension of the action on Springer sections, `springer_val` specializes
the class comparison to `SpringerDatum.picardAction` on the fibre. Existence
of coordinates and the initial Springer section are separate questions.
