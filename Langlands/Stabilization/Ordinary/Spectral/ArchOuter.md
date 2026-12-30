# Two-sided compact-finite archimedean tests

This verifies the archimedean part of `OuterDetection` for the ordinary
spectral comparison of Arthur, *A stable trace formula I*, §3, pp. 38–39
and §6, pp. 88–89. Let \(R\) be a real reductive group realized in the
units of a finite-dimensional real algebra, with maximal compact \(K\).
`ArchIndex` takes the smooth compactly supported tests in `rightSpace`
whose left \(K\)-translates also span a finite-dimensional space.
`archOuter` keeps their underlying continuous functions.

For a point \(x\), `bi_cutoff` first chooses a smooth right-invariant
cutoff equal to one on \(Kx^{-1}\). Inversion gives a left-invariant
function equal to one on \(xK\). Averaging on the right with probability
Haar measure preserves its value at \(x\) and makes it bi-invariant.

For distinct \(x,y\), choose a real linear functional \(d\) on the
ambient algebra distinguishing their images. Multiplying the cutoff by
\(d(g)-d(y)\) gives a test vanishing at \(y\) and nonzero at \(x\).
Left translates of the weighted part are controlled by precomposing
linear functionals with left multiplication. The analogous right action
is covered by the weighted test construction of `ArchKernels`.

For multiplication and conjugation, `arch_outer` first obtains
right-finite products and conjugates in the image of `arch` from its
algebra property and linearity. For the left action, the orbit of a
product lies in the product of the two finitely generated orbit spans.
The conjugate orbit lies in the image of the original span under the
conjugate-linear involution. These facts verify all three conditions of
`OuterFamily`.
