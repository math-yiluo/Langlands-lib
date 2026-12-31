# A normalized entry from real directions transverse to a wall

`LeviParabolic.HeightWall` is an internal geometric criterion for reducing
the regularity of Arthur's quotient (2.3.8) to one complex variable. It
requires a nonzero complex linear form \(L\) on the block parameters. Every
element of its kernel must satisfy `AnnihilatesHeights` for the source
parabolic \(P\) and the radical of the target \(Q\).

For a smooth representation of a closed Levi with open kernel of the
height homomorphism, `HeightWall.localFibres` gives `LocalFibres` for
any family realizing the integral on a nonempty open set for this pair.
Two parameters in that set with equal \(L\)-values have a difference
in the kernel. The integral comparison of `EntryHeightPeriod` therefore
identifies their outputs on the compact subgroup for all flat inputs.

## Transverse lines

`SameLeviFamily.dense_transverse_at_one` treats a fixed parameter \(t\)
and a nontrivial entire denominator \(D\). The real vectors \(v\) with
\(L(v)\ne0\) and \(D(t+v)\ne0\) are dense. Indeed the product
\(L(w)D(t+w)\) of two nontrivial entire functions is nonzero somewhere.
Now `dense_real_ne` applies to the product.

## Extension of the quotient

`SameLeviFamily.hasNormalizedEntryAt_of_heightWall` assumes
`MeromorphicOn` and `RealizesOn` for the unnormalized family, the height
and smoothness assumptions above, `HeightData` for both parabolics,
and a `HeightWall` for \(L\). The scalar \(r_{Q|P}\) must be constant on
fibres of \(L\). On a dense set of real directions \(v\), the scalar on
\(\sigma(z)=t+zv\) must be meromorphic at zero and the quotient on this
line must satisfy `CompactTesting.BoundedTests`. For imaginary \(t\),
imaginary \(z\) give imaginary parameters on these lines.

Take the common denominator \(D\) of `MeromorphicOn.height_periods`.
The two nonvanishing conditions at \(v\) define a nonempty open set by
the density lemma. Choose a direction there satisfying the scalar and
test assumptions. Put
\[
  \theta(s)=\frac{L(s)-L(t)}{L(v)}.
\]
Then \(\theta(\sigma(z))=z\) and \(L(\sigma(\theta(s)))=L(s)\). The
restriction of \(D\) to the line is nonzero at \(1\), hence nonvanishing
on a punctured neighborhood of \(0\). `AlongCurve.meromorphic` gives
the meromorphic entry on this line.

The open set where
\(\theta(s)D(s)D(\sigma(\theta(s)))\ne0\) is dense and contains the line
near zero with the center removed. On that set `height_periods` and the
scalar hypothesis identify the compact restrictions of the quotient
at \(s\) and \(\sigma(\theta(s))\). The criterion
`hasNormalizedEntryAt_of_curve` now gives `HasNormalizedEntryAt` at \(t\)
on the full space. This result leaves the geometric height condition
and the bounded tests to be verified in each application.
