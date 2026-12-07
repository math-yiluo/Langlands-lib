# Reduction of Kottwitz's spherical base change to its local inputs

Module `Langlands.Shimura.Unitary.KottwitzSphericalBaseChangeReduction`.

## Main result

`Langlands.Shimura.KottwitzLocal.sphericalBaseChangeExistence_of_inputs` proves
`SphericalBaseChangeExistenceStatement σ n hΦ` (module `KottwitzSphericalExistenceStatements`)
from the five propositions

| hypothesis | proposition | module |
| --- | --- | --- |
| `hC` | `GeometricChartExistenceStatement σ n` | `KottwitzTestDatumInputStatements` |
| `hX` | `FrobeniusExtensionExistenceStatement.{uU}` | `KottwitzTestDatumInputStatements` |
| `hT` | `ChartLevelTopologyStatement σ n` | `KottwitzTestDatumInputStatements` |
| `hI` | `IwasawaExponentsExistenceStatement σ n hΦ` | `KottwitzSatakeInputStatements` |
| `hS` | `SatakeIsomorphismStatement σ n hΦ` | `KottwitzSatakeInputStatements` |

at the same universe parameters `u v w uU`. The theorem is a conditional result: it states
these five propositions as hypotheses and does not prove them. Like the statement, it assumes
neither the scalar tower `E → K → A` nor `Module.Finite ℚ A`.

## The assembly

Fix `0 < n`, a prime `p` unramified in `K`, an unramified chart `c`, `θ : ℂ → ℚ̄_p`, a signature
function `nfun` with `nfun i + nfun ī = n`, and `j > 0`. Put `r = localDegree p θ nfun * j`,
which is positive (`hodgeOrbitDegree_pos`).

1. `hC` gives a geometric chart `C`, and `hX` a Frobenius extension `X` of degree `r`. The
   coordinates of `C` are a `ℚ̄_p`-linear isomorphism from `ℚ̄_p ⊗_ℚ A` onto a finite product of
   matrix algebras. Hence `ℚ̄_p ⊗_ℚ A` is finite over `ℚ̄_p`, and `A` is finite over `ℚ` by
   faithfully flat descent (`Module.Finite.of_finite_tensorProduct_of_faithfullyFlat`).
2. `hT` gives openness and compactness of `c.level` and of the integral level of `X`.
3. `exists_hodgeRepresentative` gives the Hodge representative. These data form the
   `TestDatum D`.
4. `hI` gives Iwasawa exponents `Ib` for `c.level` and `Ie` for the integral level of `X`;
   `hS` says that both Satake transforms are Satake isomorphisms.
5. `nonempty_sphericalBaseChange` builds the `SphericalBaseChange hΦ D`.

## The Hodge representative

`exists_hodgeRepresentative` takes `0 < n`, `K` unramified at `p`, a geometric chart `C`, `nfun`
with `nfun i + nfun ī = n` and a Frobenius extension `X` of degree `localDegree p θ nfun * j`.
It produces a point `g` of the similitude group over `X.field` with `IsHodgeRepresentative`:
multiplier `p`, and matrices `diag(p^{[k < nfun i]})_k` in every factor `i : K → ℂ`.

The construction is `exists_hodgeRepresentative_of_isScalarTower`, which also assumes the scalar
tower `E → K → A` because the lemmas of `KottwitzGeometricDescent` that it applies carry that
instance. `exists_hodgeRepresentative` removes the assumption. It replaces the `E`-algebra
structure of `A` by `Algebra.compHom A (algebraMap E K)`, for which the tower holds. The
involution keeps its underlying map: it is still linear because `E` acts through the centre `K`
and the involution restricts to `cmConjugation E K` there, which fixes `E`. With the unchanged
data of the unramified chart and of `C`, this gives an involution `σ'`, a chart `c'` and a
geometric chart `C'` for the new structure. The point produced for `C'` has the same underlying
data, so it is a Hodge representative for `C` by unfolding the definitions.

`exists_hodgeRepresentative_of_isScalarTower` uses `GeometricChart.exists_coordinatesOver_eq`
from `KottwitzGeometricDescent`. A
family of matrices with entries in `ℚ_p` that is invariant under the `r`-th power of the
Frobenius permutation of the factors is the coordinate family of an element of
`X.field ⊗_ℚ A`. The family `M i = diag(p^{[k < nfun i]})` is invariant because `nfun` is
invariant under `(frobeniusPerm)^{localDegree}` (`nfun_frobeniusPerm_pow_localDegree_mul`,
from `hodgeOrbitDegree_preserves`). The same holds for its inverse `N i`. This gives `x` and
`y` with coordinates `M` and `N`. Injectivity of the coordinates
(`coordinatesOver_injective`) gives `x y = y x = 1`. The involution reverses the coordinates and
exchanges the factors `i` and `ī` (`coordinatesOver_involution`), so `x^* = p · y` exactly when
`[k < nfun i] + [rev k < nfun ī] = 1` for every `k`. This follows from
`nfun i + nfun ī = n`. Hence `x x^* = p`, so `(x, p)` is a similitude point with multiplier `p`.

## The base-change homomorphism

Write `S_b` for the Satake transform of `c.level` with residue degree `1`, `S_e` for that of the
integral level of `X` with residue degree `r`, and `N` for the norm of cocharacters
`normCochar n φ r`, `a ↦ a + φ a + ⋯ + φ^{r-1} a`, where `φ = frobeniusCMPerm hΦ θ` acts through
`cocharPullback`.

- `satakeTransform_add` and `satakeTransform_smul`: the Satake transform is `ℚ`-linear, directly
  from its definition as a finite sum.
- `twoRhoPairing_cocharPullback`: `⟨2ρ, ·⟩` is invariant under `cocharPullback n G` for every
  conjugation-compatible permutation `G`. `G` permutes the factors. In a factor that crosses to
  its conjugate, `cocharPullback` replaces the coordinate `a_k` by `a.1 − a_{rev k}`. The
  coefficients `n − 1 − 2k` of `2ρ` sum to zero and change sign under `k ↦ rev k`, so the
  contribution of the factor is unchanged. Hence `⟨2ρ, N a⟩ = r ⟨2ρ, a⟩`
  (`twoRhoPairing_normCochar`).
- `cocharPullback_normCochar`: if `φ^r a = a` then `φ (N a) = N a`.
- `weylAct_normCochar`: a Weyl element commuting with `φ` commutes with `N`, and by
  `IsGaloisFixedWeylElement.pow` it also commutes with `φ^r`.
- `mapDomain_normCochar_mem`: the pushforward `N_* ψ` of every `ψ` in
  `rationalSatakeImage φ p r` lies in `rationalSatakeImage φ p 1`. The support condition comes
  from `cocharPullback_normCochar`. Weyl invariance holds because the relevant Weyl elements
  commute with `N`, are bijective, and leave `ψ` invariant. The coefficient of `N_* ψ` at `b` is
  `Σ_{N a = b} q_a (√p)^{-r⟨2ρ,a⟩} = (Σ_{N a = b} q_a) (√p)^{-⟨2ρ,b⟩}`.
- `exists_algHom_of_satake`: let `S₁ : H₁ → ℂ[X]` and `S₂ : H₂ → ℂ[X]` be `ℚ`-linear, unital and
  multiplicative into the group algebra, with `S₂` injective, and let `N : X → X` be additive.
  If `N_* (S₁ f)` lies in the range of `S₂` for every `f`, then the preimage defines a
  `ℚ`-algebra homomorphism `φ` with `S₂ ∘ φ = N_* ∘ S₁`. Multiplicativity uses that `N_*` is a
  ring homomorphism of group algebras (`AddMonoidAlgebra.mapDomain_mul`).
- `nonempty_sphericalBaseChange` applies this to `S₁ = S_e`, `S₂ = S_b` and `N`. The range
  condition is `mapDomain_normCochar_mem` combined with the two range statements of
  `IsSatakeIsomorphism`. The resulting `hom` satisfies `satake_eq` by construction.

## Sources

The construction of the base-change homomorphism through the Satake isomorphism and the norm
of cocharacters is Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. 269
(1984), §2, and Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), p. 662. The Lean proof follows the argument above.
