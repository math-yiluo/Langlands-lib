# The coefficient recursion at the common level

In the comparison in Arthur, *A stable trace formula III*, §§2 and 9,
take \(V=S\) with a finite place \(q\) in \(S\).
`CoefficientSystem.Resolved.admissibleRange` selects each allowed
semisimple part of each member of the simultaneous system at this level.
`admissibleRange_covers` shows that the selection contains every invariant
or extended endoscopic basis term detected by an admissible test.

## Ordinary coefficients

`CoefficientCase.RangeInputs.formula` uses the invariant coefficient
formula of Arthur, *A stable trace formula I*, §2, (2.8), pp. 31–32,
on admissible invariant indices at the common level. An eventual formula
after enlarging the set of places would not suffice here.
`OrbitalLevis.equalLevel` uses the empty product on the group and each
Levi, the ordinary unit at the group, and zero proper weighted factors.
In `equalLevel_invariant` the full row is the elliptic coefficient on the
elliptic domain by the empty product calculation. Off that domain every
summand is zero by elliptic support. The proper row vanishes, so (2.8)
identifies the ordinary and elliptic coefficient vectors on the selected part.

## Proper terms

`DistributionBasis.allowed_of_eval` applies localization. A nonzero value
forces the test support to meet the part, on which the Weyl polynomial
tuple is constant. Admissibility of the support then implies admissibility
of the part.

Conversely, `detect_global` concerns a **global** allowed part and a nonzero
distribution in its block. Choose a test detecting the distribution. The
part has a single global Weyl polynomial, so admissible replacement for
the singleton of parts gives a new test agreeing there in the sense of
localization. The finite place supplies the cutoff. Only this use of
replacement takes the auxiliary null subspace to be the whole test space,
with empty family of kernels. The actual basis and its stable subspace
are unchanged.

For a nonzero proper orbital input, `RangeInputs.globalImage` requires
globality of its image part. `RangeInputs.hecke` and `transfer` give
Hecke tests and matching transfer on the basis. A test detecting the
nonzero image basis vector has an admissible transfer detecting the
lower vector. Thus `AuxiliaryTransfer.allowed_of_image` gives the allowed
lower part. For a nonzero proper elliptic input, lower admissibility already
follows from `EllipticInputs`. In either case the simultaneous solution's
`Uses` identity now has no zero-extension correction on the lower label.
This proves closure for both ranges with the same lower family.

## Support at the target

`CoefficientSystem.Resolved.admissibleParts` separately assumes that a
nonzero lower elliptic coefficient with an image has an admissible image.
It combines this target support condition with ordinary elliptic support
to give the zero-extension convention in `EqualLevelDescent`. The transfer
argument above goes in the opposite direction. The construction of the
range and the coverage theorem do not require this extra hypothesis.
