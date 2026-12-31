# A sum of descendant factors over simultaneous classes

This is a derived criterion for the ambient projection in a resolved
coefficient system. Its normalization comes from James Arthur, *A stable
trace formula I. General expansions* (`arthur-stable-trace-formula-I`).
Equation (1.4), p. 19, gives the orbital measure ratio, (2.4), pp. 27–28,
uses the rational component stabilizer of the local unipotent class, and
(2.6), p. 30, divides by the central-unit stabilizer. These are the source
terms before regrouping in *A stable trace formula II. Global descent*
(`arthur-stable-trace-formula-II`), (1.4), pp. 12–13, and (2.8), p. 25.
The full rational component group in the regrouped formula has a different
role from the component stabilizer here.

Fix an orbital class $a$, an admissible label $e$ over its semisimple
part and the levels of the raw family. A `SystemCover` supplies measured
pair descent at some bounded lift of each rational semisimple class that
admits such a lift. A `ClassLift` $L$ represents a simultaneous class $c$
by a pair $p$ on one of these lifts and carries its descent data.
For a transported unipotent factor $v$, `ClassLift.term` is

$$
\frac{v}{|U_p|\,|D_p|},
$$

where $U_p$ consists of central units stabilizing the pair up to the
rational and local conjugacies and $D_p$ consists of rational components
stabilizing the local unipotent class. Both orders descend to $c$.
For $D_p$ the key input to `SimultaneousClass.componentOrder` is
`SameRationalClass.stabilizer_card` in `PairStabilizer`. The lift has weight
one, so `ClassLift.term_eq` identifies this quotient with $c.\mathrm{term}(v)$.
Under `UnipotentRawProjectionStatement` and compatibility of the ambient
raw products with changes of representative, `ClassLift.term_unique` then
uses uniqueness of the transported factor to compare any two such terms.

`LiftFactors` requires a function $b$ to be zero at weight zero and to be
a factor from a lift at every other class. Under the same hypotheses and
the cover, `SystemCover.existsUnique_factors` constructs this function by
choosing one measured row per nonzero-weight class. Uniqueness holds by
comparison of lifts. `LiftFactors.term_of_lift` permits evaluation using
any lift. If the ambient raw coefficient vanishes on rows of weight zero,
`LiftFactors.classFactors` recovers the raw identity on every row.

`SystemClassSum` requires the equality

$$
a_{\rm ell}(e)=\sum_c \frac{i(c)b(c)}{|U_c|\,|D_c|}
$$

for such a function, with $i(c)$ the source weight. It requires
compatibility, vanishing as above, finite semisimple image of the
nonzero-weight classes, and finitely many zero-weight classes, each with
a measured row. The cover gives finite fibres above the first image via
`ClassLift.finite_fibre` and measured rows at all nonzero weights via
`ClassLift.row`. Thus the sum really is finite. Keeping the zero classes
accounts for the requirement that the projection have an expansion even
on classes contributing zero.

Under the cover, admissibility, equality of semisimple parts and the
unipotent raw projection input, `SystemCover.projection_iff` proves that
this criterion is equivalent to projection. In the forward direction the
projection gives the finiteness, measures, vanishing and compatibility,
and the unique factors give the sum by `ClassFactors.projection_iff`.
The converse uses the recovered raw identities and the same lemma.
`systemData_iff_classSum` applies this equivalence at every nonunipotent
elliptic label over the given semisimple part. It retains admissibility
of the original orbital label and the cover as explicit requirements.
This argument does not establish those requirements or the ambient
coefficient equality independently.
