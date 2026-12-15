# Paired segments from cohomological induction of lines

`SingleTranslation.RealPairedSegmentLine` specifies cohomological induction
from a parabolic line on the two equal halves of the paired frame. The
Levi projection is the block diagonal part, and the line has diagonal
entries `segmentDiagonal k m d`. Here $k+1$ is the length of the segment and
$m$ is the increase in its discrete parameter $t$. Assume $t\ge 0$.

`realDiagonalFixedPaired` proves `RealDiagonalFixedBlock` from such a
realization at $m=0$. `RealDiagonalRaisedPairedStatement` assumes in addition
to the realization at $m$ that the original block is obtained in the same
degree from the tensor of that line with the extremal coefficient. It
concludes `RealDiagonalRaisedBlock`. Both results allow an arbitrary complex
inducing twist.

The common estimate uses `realDiagonalPairedSpectrum` at $t+m$ after taking
real parts of the diagonal entries. In the fixed case the grading properties
from `singleData` allow `realDiagonalLineCharacter` to compute scalar central
action, and `realDiagonalSingleStrings_zero` identifies its support. In the
raised case `realDiagonalRaisedPaired` uses the two realizations for the
exterior shift and applies `realSingleSegmentTranslation` to project to the
original block. `realDiagonalSingleStrings` identifies the projected character
with the desired two strings after twisting.
