# Coefficients and actions at compact open Hecke level

Both statements are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. Let
`Kc` be a compact open subgroup of a topological group `G`, and let `R` be a
commutative ring.

`LevelHeckeCombinationLinearStatement` uses a fixed finite set `s ⊆ G`
and the element `∑_{g ∈ s} algebraMap k R (c(g)) • [Kc g Kc]` defined by
`levelHeckeCombination`. It asserts additivity in `c : G → k`, homogeneity
with respect to `a : k` acting on the result through `algebraMap k R`,
and equality in the Hecke algebra over `R` after replacing the
coefficients by their images under `algebraMap k k'` in a compatible
tower `k → k' → R`.

`LevelHeckeActionMultiplicativeStatement` uses a left module `M` over
`LevelHeckeAlgebra R Kc.subgroup` with compatible `R`-scalars. Write `T(a)`
for the `R`-linear endomorphism `DistribSMul.toLinearMap R M a`. It asserts
`T(a * b) = T(a) ∘ T(b)` and `T(a ^ m) = T(a) ^ m` for every `m : ℕ`,
including the identity operator at `m = 0`.

The coefficient identities come from the finite sum and the ring maps
in the scalar tower. The operator identities express associativity and
the unit law of the module action. For Kottwitz's isolating Hecke
function, these laws allow one to apply finite combinations of the same
double-coset operators with extended coefficients and to interpret
Hecke powers as iterated operators.

## Sources

- W. Casselman, *Introduction to the theory of admissible representations
  of p-adic reductive groups*, draft of 1 May 1995, §2.2, printed pp. 23–24.
  This gives the convolution product and the induced module action on
  compact open fixed vectors. Source `casselman-1995-admissible-representations`,
  SHA-256 `78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`.
- A. Borel, *Admissible representations of a semi-simple group over a local
  field with vectors fixed under an Iwahori subgroup*, Invent. Math. 35
  (1976), 233–259, §§1.1–1.2, printed pp. 235–236. This gives
  convolution, the double-coset characteristic functions and their action.
  Source `borel-1976-iwahori-fixed-vectors`, SHA-256
  `3ad914b1d2dc0dd892d1e566cb4b34b5abb702035824a4315cbc5f13218eb1af`.
  [Journal article](https://doi.org/10.1007/BF01390139)
- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), 653–665, §1, printed
  pp. 655–656, and §5, printed p. 661. These are the choice of the isolating
  function over the coefficient field and its use in the trace identity.
  Source `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
