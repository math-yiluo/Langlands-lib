# Equality of exact classes from full Jacquet detection

`exactClasses_eq_of_detectedDifference` takes two exact classes \(x\)
and \(y\) whose Jordan–Hölder factor vectors are supported on constituents
of the increasing segment induction. The support of the factor vector
\(w\) of \(x-y\) is contained in the union of the two supports.
`jacquetOnFactors_factorMap` transfers equality of the full Jacquet
classes to vanishing of the Jacquet image of \(w\).

Full Jacquet effectivity detection applies to \(w\) and \(-w\) because
both have zero Jacquet image and the same support bound. Their
coefficients are nonnegative, so \(w=0\). Applying the realization map
and its left-inverse identity `realize_comp_factorMap` yields \(x=y\).
[Full Jacquet effectivity detection](LocalFieldSegmentJacquetDetectionProof.md)
