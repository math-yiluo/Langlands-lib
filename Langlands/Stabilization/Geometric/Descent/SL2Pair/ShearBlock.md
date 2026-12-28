# The ordinary Jordan block at the quarter turn and shear

Arthur, *A stable trace formula II*, §1, (1.4), (1.8) and pp. 15–16,
uses a basis obtained by descent to express the coefficients. The
normalizations of the orbital distributions matter even for zero
coefficients. This module derives a criterion for constructing such
a basis at the mixed element in the split product over the rationals.
The endoscopic calculation uses quasi-splitness as in *A stable trace
formula I*, §§1–2 and §7 (7.4), and concerns the sum in II, §2 (2.8).

For an ordinary germ transport `R`, an `Assembly` consists of a diagonal
rescaling fixing regular orbital vectors, a choice of bases for all
semisimple blocks after the rescaling, and the Jordan basis property at
the specified part. With trivial local rational components,
`assembly_iff` applies `neutralInput_iff` to characterize existence.
`coordinate_form` identifies each new coordinate with the original
transported unipotent form. `single_iff` separates one orbital label
from all the others in the criterion.

Write \(e\) for the orbital label of the quarter turn with the shear.
`ShearBlock` requires that the transported forms span the original
block of \(e\), and that each other orbital form in that block occurs
among them. It makes no requirement on the value at \(e\).

The specialization assumes the group and localization results in
`SL2Pair`, the essential places in \(S\), an ordinary germ transport,
`RawQuarterTurn`, the ambient raw projection at \(e\) and the model
unipotent source. In particular, the measured matching and the raw
invariant descent identity at a lift are inputs. Under these assumptions
`scaled_iff` proves that a unit multiple of the form at \(e\) occurs
among the transported forms exactly for the shear normalization. Indeed
`unique_shearScale` supplies one such multiple at the model label.
Independence of the transported forms forces both the label and the
scalar for any other occurrence to agree with these.

Thus `basis_iff` and `existsUnique_basis` show that `ShearBlock` is
equivalent to existence of a unique unit allowing assembly when only
the form at \(e\) is rescaled. The other choices of bases can vary.
`assembled_label` identifies the model coordinate in every such assembly.
With the additional hypothesis `C.EllipticInputs`, `assembled_sums`
proves admissibility, ellipticity and preservation of the projection.
It computes the invariant and endoscopic elliptic coefficients of the
assembled family as the corresponding rational sums, allowing arbitrary
values away from the distinguished rational class. The proof transports
the invariant coefficient through the block change and uses the
quasi-split recursion for the endoscopic coefficient. The span and the
other orbital inclusions in `ShearBlock` remain hypotheses for existence.
