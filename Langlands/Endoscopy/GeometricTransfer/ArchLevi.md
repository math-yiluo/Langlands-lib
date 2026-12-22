# Restriction on raw functions and induction on semisimple supports

For the induction of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue* I.5.2, I.5.5 and I.5.7 (2), consider a continuous linear map
on the original spaces of test functions. `RawRestriction` assumes the
normalized restriction formula for orbital integrals on a dense set of Levi
indices, compatibility with a continuous map of parameters, continuity of
the parameter on Levi indices and continuity of each Levi orbital function
in the regular variable. The ambient and Levi parameters include smooth
localization. Constructing a constant term integral with these properties
is outside this argument.

On the ambient orbital kernel the regular formula implies vanishing on the
dense set. Continuity implies vanishing everywhere on the regular locus,
which proves `kernel`. Thus `descend` is defined and continuous by the
quotient topology. For `detects`, shrink the parameter neighborhood to an
open one. The intersection of its preimage with the dense set is dense
in that preimage. Apply the same continuity argument there. These steps
give the data `restriction` used in `ArchInduction` for the measured
transpose. `induce_raw` evaluates that induction in fixed Haar coordinates
on the class of an original test function.

`sourceParameter` and `stableParameter` use smooth localization on the
invariant quotient and auxiliary stable quotient, respectively. For a
parameter detecting the specified set on semisimple elements and satisfying
`JordanParameter`, `sourceParameter_over` and `stableParameter_over` give
the two identifications used by `induceOver`. The source identification
uses representatives for the semisimple classes and the unipotent classes
in the centralizers. On the stable side the support is pulled back along
the auxiliary projection.
