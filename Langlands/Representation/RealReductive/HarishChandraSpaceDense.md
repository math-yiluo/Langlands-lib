# Density of the Harish-Chandra space

Module: `Langlands.Representation.RealReductive.HarishChandraSpaceDense`.

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact` and
any Fréchet representation `π` of `G`, the smooth `K`-finite vectors
`harishChandraSpace R π = kFiniteVectors ⊓ smoothVectorsFrechet` are dense in the
representation space. No admissibility is assumed. For admissible `π` this is the density of
`K`-finite vectors stated in A. W. Knapp, *Representation Theory of Semisimple Groups*,
Princeton, 1986, the paragraph preceding Theorem 8.9 (printed p. 212), combined with
Proposition 8.5. The module proves the general statement.

## Main results

- `topologicalClosure_harishChandraSpace R π`:
  `(harishChandraSpace R π).topologicalClosure = ⊤`.
- `dense_harishChandraSpace R π`: `harishChandraSpace R π` is dense.

## Proof

The proof is the construction in the Library's `kFiniteVectors_le_smoothVectorsFrechet`
(module `AdmissibleKFiniteSmooth`), with the averaging weights restricted to left-finite
functions. Take Haar measure `μ` on `G`, the Haar probability measure `ν` on `K`, and the
embedding `j : G → 𝔸`. Let `s` be the set of vectors
`compactAverage ν π|_K c (gardingVector μ π j F w)` with `F` a Gårding test function, `w` any
vector and `c` a left-finite continuous function on `K`. Let `P` be the span of `s`.

- `P` consists of `K`-finite vectors: averages against left-finite weights are orbit-finite
  (`isOrbitFinite_compactAverage`).
- `P` consists of smooth vectors. By `tendsto_compactAverage_gardingVector`, the Lie derivative
  of a generator along `X` is the finite sum over a basis index `i` of averages with weight
  `c * adjointCoord … (-X) i` of Gårding vectors of the left derivatives of `F`. Here
  `adjointCoord Z i` is the function `k ↦ coordᵢ (j(k⁻¹) Z j(k))`. It is left-finite: its left
  translate by `h` is `adjointCoord (j(h) Z j(h⁻¹)) i`, and `A ↦ adjointCoord A i` is linear,
  so all translates lie in the span of `adjointCoord (bₘ) i` over a basis `bₘ` of `𝔸`. Products
  of left-finite functions are left-finite (`IsLeftFinite.mul`). So the derivative lies in `P`,
  and `le_smoothVectorsFrechet` together with `exists_hasLieDerivativeFrechet_of_mem_span`
  gives `P ≤ smoothVectorsFrechet R π`.
- `P` is dense. Every vector `y` is a limit of Gårding vectors `gardingVector μ π j F y`
  (`mem_closure_gardingVector`). Every vector `w`, in particular every Gårding vector, is a limit
  of averages `compactAverage ν π|_K c w` with `c` left-finite
  (`Langlands.Analysis.mem_closure_compactAverage_isLeftFinite`). The hypothesis that
  left-finite functions separate points is `exists_isLeftFinite_ne_maximalCompact`. Hence the
  closure of `P` contains all Gårding vectors and therefore every `y`.

Since `P ≤ harishChandraSpace R π`, the Harish-Chandra space is dense.
