# A discrete lift from two normalized product comparisons

`KPTraceProductLiftStatement` gives a criterion for a lift at one distinguished place. It uses the local hypotheses and measure choices of `KPFiniteTraceLiftStatement`, including a positive rank, Steinberg data in all ranks, either allowed Hilbert pairing, and a linear irreducible square-integrable representation with open-kernel scalar character trivial on the $n$th roots of unity. The distinguished covering family consists of genuine irreducible admissible representations with a common unitary central character.

Write $T_i$ for their traces and $T$ for the linear trace multiplied by $|n|_F^r$ and divided by `kpCharacterLiftConstant F r n c`. Let $S$ index a finite auxiliary comparison and $J$ the finite distinguished family. At each auxiliary place take a function $A_v$ and functions $R_{v,k}$ indexed by $S\sqcup J$. Assume `KPTraceRangeNorm` for each such list and $A_v$, as supplied for discrete local trace data by `kpDiscreteTraceNorm`. The two assumed identities are
$$
\sum_{a\in S}\prod_v R_{v,\mathrm{inl}(a)}=\prod_v A_v,\qquad
\sum_{i\in J} T_i\prod_v R_{v,\mathrm{inr}(i)}=T\prod_v A_v.
$$
They hold for all auxiliary inputs and, in the second identity, all central-average matching pairs at the distinguished place with the covering test nonzero only over regular semisimple elements with determinant an $n$th power.

`kpTraceRangeCancellation` replaces each auxiliary list by its range, counting fibres of the resulting map from $S$ to tuples of functions. These counts give the natural multiplicities in `kpTraceProductCancellation`, so a fixed subset of $J$ has trace sum $T$ for all distinguished inputs. `kpTraceProductLift` takes the subtype of this subset and applies `kpFiniteTraceLift` to the resulting unweighted local comparison. It finds a member of $J$ satisfying `IsKPCharacterLift` and square integrability modulo the center for every quotient Haar measure. The criterion does not construct the product comparisons.
