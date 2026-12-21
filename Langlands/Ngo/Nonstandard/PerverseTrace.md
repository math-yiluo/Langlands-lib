# Arithmetic traces from perverse semisimplifications

The passage from §8.8.6 to §8.8.7 in Ngô, *Le lemme fondamental pour les algèbres de Lie*, uses the graded comparison on the good open to obtain trace equalities for the local calculation. This module proves the trace implication for arithmetic bounded constructible complexes on a separated scheme $X$ of finite type over a finite field $k$, with $\ell$ invertible in $k$.

`arithmeticTrace` evaluates the trace function of the [Weil realization](../../Correspondence/Laumon/FourierRealization.md) at a point over `FiniteField.galoisExtension k n`, the chosen degree $n$ extension for $n>0$. It is invariant under isomorphisms and additive in distinguished triangles. For the latter, use the [triangulated realization](../../Geometry/Perverse/ArithmeticExtensionsProof.md) and `WeilComplex.traceFunction_eq_add_of_distTriang`.

A short exact sequence in the arithmetic perverse heart [comes from a distinguished triangle](../../Geometry/Perverse/GenericRankProof.md). Any fixed shift of this triangle is again distinguished. Thus the trace on the shifted objects is additive, and `arithmeticTrace_shift_of_common` gives equality whenever the two perverse sheaves have a [common semisimplification](SplitExtension.md).

## Reassembling the complex

`additive_eq_of_pieces` applies in a triangulated category with a t-structure. Let $K,L$ be bounded for this t-structure. Suppose an isomorphism invariant $\chi$ additive on distinguished triangles agrees on their double truncations $\tau^{\ge i}\tau^{\le i}$ for every $i$. Below both lower bounds the upper truncations are zero. For each successive $i$ the truncation triangle gives
$$
\chi(\tau^{\le i}K)=\chi(\tau^{\le i-1}K)+\chi(\tau^{\ge i}\tau^{\le i}K).
$$
The same identity for $L$ propagates equality until the common upper bound. This induction uses the ordered terms of the triangles and requires only an addition operation on the target.

`arithmeticTrace_eq_of_perverse` applies this to the [bounded middle t-structure](../../Geometry/Perverse/MiddleAmplitudeProof.md). The [graded piece isomorphism](../../Geometry/Perverse/PerverseExtensionsProof.md) identifies each double truncation with the corresponding perverse cohomology object shifted by $-i$. Consequently a common arithmetic semisimplification in each perverse degree gives equality of the trace functions of the two original complexes. The proof is independent of any splitting of those complexes or any realization as Hitchin direct images.
