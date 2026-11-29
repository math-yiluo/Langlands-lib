# Dense Laurent-series embedding at a Dedekind place

`exists_laurent_embedding_at_place` constructs an embedding of the fraction
field of a Dedekind domain of positive characteristic into a Laurent series
field at a nonzero maximal ideal of finite residue field. Its image is dense.
Elements of the Dedekind domain have valuation at most one, and those of
valuation strictly less than one form the given ideal.

Localize at the prime to obtain a discrete valuation ring, then complete at
its maximal ideal. The completed ring has the same finite residue field and
the image of a uniformizer is a uniformizer. The power series equivalence
from `CompleteDVRPowerSeries` uses this uniformizer. This implements the
equal-characteristic structure theorem of Serre, *Local Fields*, II §4,
Theorem 2 (p. 33).

The map to power series extends to the fraction field with values in the
Laurent series field. Each power series agrees modulo any prescribed power
of `X` with an element of the original local ring because the adic
completion maps to the same quotients. The powers of the valuation of `X`
are cofinal among the nonzero valuation radii, so the closure of the
fraction field contains the power series ring. This closure is a subfield
and therefore contains all Laurent series. The strict valuation inequality
on the power series ring detects its maximal ideal. The local maps from the
localization to the completion and then to power series pull this ideal
back to the maximal ideal of the localization, which contracts to the
original prime.
