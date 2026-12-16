# Proof of regular virtual correction from the even-degree comparison

`harrisKottwitzRegularVirtualCorrectionOfEvenComparison` proves
`HarrisKottwitzRegularVirtualCorrectionOfEvenComparisonStatement`.
Assume the comparison, division and virtual admissibility. Fix the supplied
reference `Z`. Apply the reverse direction of
`harrisKottwitzRegularVirtualParityReduction` at `Z`. To obtain
`CanCorrectVirtual`, it suffices to supply a matching family of finite parity
when $[E:\mathbb Q]n$ is even. The reduction handles odd degree itself.

In even degree, apply the comparison to this `Z`. Unpack the Dieudonné
realization $\Delta$ over `LocalResidueClosure v.1`, the changes $b_0,b_p$,
the away frame, the match at $p$ and the equivalence of norm tests. Take
$\Delta$ as the witness for the parity reduction. For the differences, apply
`VirtualReference.RationalAwayFrame.exists_differences`. Regularity comes
from `hadm.regular` and the geometric conjugacies away from $p$ come from
`hadm.matching.2.1`. The lemma combines the away frame with the match at
$p$ for $b_p$ and uses the norm equivalence at scalar one to obtain
`β.FiniteParity L` for the resulting matching family `β`.

This supplies `Z.Differences compatibility U t Δ β` with the original
period `r` and the very same $\Delta$. The reduction gives localization
for every unobstructed family and realization for every matching family and
lift with its chosen $\Delta$. This is the correction step corresponding to
the end of the proof of Lemma 18.1 in R. Kottwitz, *Points on some Shimura
varieties over finite fields* (1992), pp. 439–440
(`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`).
