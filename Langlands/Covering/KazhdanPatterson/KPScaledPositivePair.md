# Positive matching pairs from scaled compact characters

`KPScaledPositivePairStatement` applies at a trace place $p$ with the orbital matching property `HasScaledPowerMatch` for $W$. If the ordinary representation has nonzero distribution on a test satisfying `IsScaledTest n W`, then `p.HasPositivePair` holds. A single pair matches for the compatible central characters, gives a strictly positive normalized linear trace and gives nonnegative traces on every covering term. This criterion also applies when the residue characteristic divides $n$.

## Derivation

`kpScaledPositivePair` applies `kpCentralMatching_of_orbital` to the positive multiple of the root sum and to the compact character on the cover supplied by the matching property. The positive change of central Haar measure in `KPTracePositivePair` rescales the latter test uniformly in the center character. Its trace is nonnegative by `kpCompactCharacterDetection`.

On the linear side the input is a left translate. Nonvanishing gives strictly positive trace on the untranslated character by the same detection theorem. Trivial action of the scalar roots makes the trace on their sum $n$ times this positive trace. Both the Weyl ratio in the matching property and the trace place factor are positive. The latter follows directly from nonvanishing of $n$ in the local field and `kpCharacterLiftConstant_pos`.
