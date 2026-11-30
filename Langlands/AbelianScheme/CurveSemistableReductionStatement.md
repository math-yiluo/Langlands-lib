# The semistable reduction theorem for curves

`Langlands.AbelianScheme.CurveSemistableReductionStatement` is the
semistable reduction theorem for smooth proper curves over the fraction
field of a discrete valuation ring, in the form obtained by localizing the
semistable model at the points over the closed point. The module states
the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `W` (`IsDiscreteValuationRing W`, a domain)
  with fraction field `L` (`IsFractionRing W L`);
- a scheme `C` with a morphism `c : C ⟶ Spec L` such that
  `IsSmoothProperCurve c` (from `Langlands/AbelianScheme/CurveAlbanese.lean`):
  `c` is smooth of relative dimension one, proper and geometrically
  connected.

The conclusion is that there is a field `L'` with an `L`-algebra
structure, finite (`Module.Finite L L'`) and separable
(`Algebra.IsSeparable L L'`) over `L`, with the following property. For
every discrete valuation ring `W'` in universe `u` with algebra structures
`W → W'`, `W' → L'` and `W → L'` such that `IsLocalHom (algebraMap W W')`,
`IsFractionRing W' L'`, `IsScalarTower W W' L'` and `IsScalarTower W L L'`,
there are

- a scheme `X` with a morphism `x : X ⟶ Spec W'` such that
  `IsSemistableCurve x` (from `Langlands/AbelianScheme/SemistableCurve.lean`:
  `x` is proper and flat, and its fibres over the geometric points given by
  algebraic closures of the residue fields are reduced, connected,
  one-dimensional curves whose points are smooth or ordinary double
  points);
- with `X` normal: `Langlands.AlgebraicGeometry.HasNormalStalks X`, every
  stalk of `X` is an integrally closed domain;
- and a morphism `i : C ×_L L' ⟶ X` from the base change
  `pullback c (Spec.algebraMap L L')` of `C` to `L'`, such that the square

  ```
  C ×_L L'  --i-->  X
     |              |
     c'             x
     v              v
  Spec L'  ----->  Spec W'
  ```

  is a pullback (`IsPullback`), where `c'` is the projection
  `pullback.snd c (Spec.algebraMap L L')` and the bottom map is
  `Spec.algebraMap W' L'`. So `C ×_L L'` is the generic fibre of `X`.

The binders of `W'` are those of
`Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement`. As the
Markdown of that statement explains, the rings `W'` are, up to
isomorphism over `W` and inside `L'`, the localizations `W₁_m` of the
integral closure `W₁` of `W` in `L'` at its maximal ideals `m`, which are
the primes of `W₁` over the closed point of `Spec W`: `W₁` is a Dedekind
domain, finite over `W` because `L'` is finite and separable over `L`, and
a ring `W'` as above is integrally closed in `L'`, contains `W₁`, and
contains the discrete valuation ring `W₁_m` for the maximal ideal
`m = W₁ ∩ 𝔪_{W'}`, so equals it.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF
page `p + 7`), §9.2, Theorem 7 (Semi-stable Reduction Theorem, printed
p. 246, PDF p. 253), stated without proof there and attributed to Deligne
and Mumford and to Artin and Winters: let `R` be a discrete valuation ring
with fraction field `K` and let `X_K` be a proper, smooth and geometrically
connected curve over `K`. Then there exist a finite separable field
extension `K'` of `K` and a semi-stable curve `X'` over the integral
closure `R'` of `R` in `K'` with generic fibre `X'_{K'} ≅ X_K ⊗_K K'`.
Furthermore, `X'` can be chosen to be regular.

The Lean statement follows from this with `K = L`, `K' = L'`, `R' = W₁`:

- For a maximal ideal `m` of `W₁`, let `X'_m = X' ×_{W₁} W₁_m`. It is
  proper and flat over `W₁_m`, and its fibre over a point of `Spec W₁_m` is
  the fibre of `X'` over the corresponding point of `Spec W₁`, with the
  same residue field, so `X'_m` is a semistable curve over `W₁_m`. The
  genus condition of BLR's Definition 6 plays no role: `IsSemistableCurve`
  does not contain it.
- The local rings of `X'_m` are local rings of `X'`, because `W₁_m` is a
  localization of `W₁`. If `X'` is regular, they are regular local rings,
  hence integrally closed domains, and `X'_m` is normal. The Lean
  statement asks only for normality, which is the hypothesis of BLR §9.7,
  Corollary 2 (see
  `Langlands.AbelianScheme.SemistableJacobianNeronStatement`).
- The generic fibre of `X'_m` is `X' ×_{W₁} L' ≅ C ×_L L'`, which gives the
  pullback square after identifying `W'` with `W₁_m`.

Artin and Winters, *Degenerate fibres and stable reduction of curves*,
Topology 10 (1971), prove the theorem from regular models of curves, with
the resolution of singularities of excellent two-dimensional schemes
(Lipman). Deligne and Mumford, *The irreducibility of the space of curves
of given genus*, Publ. Math. IHÉS 36 (1969), deduce it from the
semiabelian reduction of Jacobians (Grothendieck, SGA 7 IX). The module
`Langlands/AbelianScheme/JacobianPotentialSemiabelianReduction.lean`
derives `Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement`
from the present statement, so a proof of the present statement that goes
through the semiabelian reduction of Jacobians or of abelian varieties
would make that derivation circular.
