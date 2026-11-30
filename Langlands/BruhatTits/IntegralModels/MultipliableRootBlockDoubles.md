# The double root inside a multipliable root block

Module `Langlands.BruhatTits.IntegralModels.MultipliableRootBlockDoubles`. All declarations
are at an arbitrary universe `u`, in namespace `Langlands.BruhatTits.IntegralModels`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F` its maximal unramified field
with integers `O = fixedFieldIntegers F`, `G` an affine group over `K` with building data `C`,
`x` a point of the apartment, and `a` a relative root whose double `2a` is again a relative
root, so that `U_{2a} ⊆ U_a`.

## Statements

- `MultipliableRootBlockDoubleExistenceStatement`: a proposition (this module does not prove
  it; module `MultipliableRootBlockDoubleExistence` does). For every such `F, G, C, x, a`, affine representatives `q : U → G` of the root subgroup
  of `a` and `q₂ : U₂ → G` of that of `2a`, a homomorphism `k : U₂ → U` with `k ≫ q = q₂`, and
  a depth `r ≥ 0`, there are smooth models `M` of `U` and `M₂` of `U₂` over `O` whose integral
  points map in `G(K)` onto the block `U_{a,x,r} U_{2a,x,r}`
  (`C.apartment.filtrationBlock x (fun _ => r) a`) and onto `U_{2a,x,r}`
  (`C.apartment.filtration x (2a) r`), and a homomorphism `φ : M₂ → M` extending `k` whose
  underlying morphism of schemes is a closed immersion.

- `isClosedImmersion_of_integralPoints_eq hext N N' hN hN' L L' hL hL' hNN hLL ψ hψ φ`: let
  `R` be a domain with fraction field `K`, let `N, N'` be smooth models over `R` of a group
  `W` over `K` with `N(R) = N'(R)`, and `L, L'` smooth models of a group `V` with
  `L(R) = L'(R)`. Suppose smooth homomorphisms extend over `R`
  (`IntegralModel.HasSmoothHomExtension`). If some homomorphism `ψ : L' → N'` extending
  `k : V → W` is a closed immersion, then every homomorphism `φ : L → N` extending `k` is a
  closed immersion.

  Proof: the extension property gives isomorphisms `N' ≅ N` and `L ≅ L'` over the identity
  (`IntegralModel.isoOfIntegralPointsEq`). The composite `L ≅ L' → N' ≅ N` and `φ` agree on the
  generic fibre, so they are equal (`IntegralModel.hom_eq_of_generic`). A closed immersion
  composed with isomorphisms is a closed immersion.

- `multipliableRootBlockDouble_of_existence h`: `MultipliableRootBlockDoubleExistenceStatement`
  implies `MultipliableRootBlockDoubleStatement` (module `MinimalCongruentFactorModels`), the
  same closedness for every homomorphism between any smooth models of `U` and `U₂` with these
  integral points.

  Proof: the representatives `q` and `q₂` are monomorphisms, hence injective on rational
  points, so two models with the same image of integral points in `G(K)` have the same integral
  points. Smooth homomorphisms extend over `O`
  (`IntegralModel.fixedField_hasSmoothHomExtension`), and
  `isClosedImmersion_of_integralPoints_eq` transfers closedness from the models supplied by
  the existence statement.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Theorem 8.5.2, asserts that for
every relative root `a` the inclusion `U_a → G` extends to a closed immersion of the model
`𝒰_{a,x,f}` of `U_{a,x,f(a)} · U_{2a,x,f(2a)}` into the model of `G(K)_{x,f}`, while the open cell of that theorem has factors
only for the non-divisible roots; for a multipliable root `a` and the constant function `r`
that factor is the model of the block `U_{a,x,r} U_{2a,x,r}`, the model `𝒰_{a,x,r,s}` of KP
Proposition C.5.1 at `s = r`. KP Lemma 8.5.5 is a criterion under which the factors of an open
immersion `∏ 𝒳ᵢ → 𝒳` of smooth affine group schemes are closed immersions; it applies to
the factors of the open cell. The book does not state separately that the model of `U_{2a,x,r}` is a closed
subgroup scheme of the block model; the two propositions of this development isolate that
assertion, from which the closed immersion for the divisible root `2a` follows by composition.
The reduction from the existence form to the form for all models is an internal step derived
from the uniqueness of smooth models with given integral points over the maximal unramified
integers.
