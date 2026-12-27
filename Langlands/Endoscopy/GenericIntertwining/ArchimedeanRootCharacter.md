# Changing the character in all wall tests

`RootSpectrum.standard` replaces each wall spectrum by its standardization
from `ArchimedeanWallCharacter`. The axes are unchanged. Standardization
commutes with taking duals, so the opposite-ray convention is preserved.

`RootSpectrum.VolumeMatch r` asks that, on every single crossing with
identity representatives, the volume ratio computed from the graded
spectrum equal \(r^n\), where \(n\) is the **real** dimension of the
integration space in exponential coordinates. Here \(r\) is the relative
scale per real coordinate. The two specializations are as follows.

* `real_match` uses \(r=\sqrt{|a|}\) for the real character parameter
  \(a\). The rank of the real blocks, counting an induced block twice,
  must equal \(n\).
* `complex_match` uses \(r=\sqrt{\|a\|}\) for the complex character
  parameter \(a\). The number of complex coordinates must equal \(n/2\).
  Each pair of real coordinates thus contributes \(\|a\|\). A fixed
  factor in the standard volume stays in the initial measure.

These are consequences of the real and complex `WallSpectrum` volume
formulas. The dimension comparisons with a particular list of blocks
are hypotheses.

`RootSpectrum.changeCharacter` takes `TraceAxes`, `VolumeMatch r` and
the standard wall tests at scale \(s\) and proves the desired wall tests
at scale \(rs\). `RootBases.rootVolume_mul` computes the effect of this
change before pushing forward by the exponential chart. To see that
both orders acquire the same power, use the trace axis to find the two
refinements of the wall. Cartan transport sends a basis of the inner
nilradical to a basis of the opposite nilradical, so `finrank_wall`
gives equality of the inversion dimensions. Substitution reduces the
two tests to `WeylLift.LineTests.changeCharacter`, which rescales the
continuations and accounts for the change in the density.
