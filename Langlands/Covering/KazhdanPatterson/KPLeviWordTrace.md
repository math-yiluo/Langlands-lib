# Hecke words on orthogonal sums for proper Levi terms

`kpLeviWordTrace T Y` evaluates the operator trace of a word in the bounded operators $Y_w$ composed with a test operator $T$. The test can incorporate a global intertwining operator. For an orthogonal family of closed subspaces $S_i$, `kpLeviWeight S T i` is the trace of the compression of $T$ to $S_i$.

Assume $T$ is trace class and has range in the closed span of the family. `hasSum_kpLeviWeight` extends the family by the orthogonal complement of its closed span and applies `hilbertSum_trace_hasSum`. The added compression vanishes by the range hypothesis. This adapts the orthogonal sum argument of `KPDiscreteTraceSum` to indexed subspaces of an arbitrary Hilbert space.

If each letter acts by a scalar on each $S_i$, `hasSum_kpLeviWeight_mul_word` obtains the absolutely convergent expansion for every finite word. Cyclicity moves the word to the right of $T$. The range condition still holds, and each compressed operator is the original compression times the product of the letter scalars. The argument allows off-diagonal terms of $T$ between distinct summands.

`kpLeviWordTrace_expansion` applies this result to the letters `heckeLetters` for a family of Satake parameters, with a small index type. The operator norm of the unconjugated letter bounds its scalar on every summand of nonzero weight. Indeed `kpLeviWeight_support` supplies a vector whose image has nonzero projection back to its summand. The block hypothesis is needed only on such summands. It asks for either a proper ordinary product or a product of systems in the given lower-rank family. Together these give `KPBlockWordExpansion`.

This is an internal trace calculation. Applications still need trace class and the range condition, the orthogonal subspaces with their unramified action, and the block factorization of the contributing parameters.
