# The spherical contribution away from a finite place

`EvenOrthogonalSphericalFactorizationStatement` in
`Langlands.Global.EvenOrthogonalGroupScheme` states a consequence of
the integral factorization used in Arthur, *The endoscopic classification
of representations*, §2.3, pp. 84–85, (2.3.13)–(2.3.14). The local
integral and its measure are those of p. 82, (2.3.7). At unramified
places the familiar calculation is the Gindikin–Karpelevich formula,
as in W. Casselman, *The unramified principal series of p-adic groups I*,
Compositio Math. 40 (1980), Theorem 3.1. Here the local scalar is
specified by its integral for the chosen special maximal compact also
at the exceptional places. No split root formula is imposed there.

## Global and local hypotheses

Use `G = evenSO K m d`, cuts `c` without a wing, and the global hypotheses
on `P,P',M`, the root presentation `r`, the maximal compact `𝒦`, the
Iwasawa data and the automorphic `φ` of `EvenOrthogonalPlaceFactorizationStatement`.
Only the integral over the finite places away from `u` enters. Its
measure `mu_fin` satisfies `IsPinnedAwayMeasure` for the family `D`.
The local characters away from `u` are the components of one rational
rescaling of the standard adelic character.

For each finite `v ≠ u` take a special maximal compact `U v` extending
a special maximal compact of the residual group of the Levi, in the
sense of `IsSpecialCompactExtension`. It gives the Iwasawa decompositions
for the chambers and induces the integral compacts on the GL factors.
Its adelic image lies in `𝒦` and acts trivially on `φ` on the right.
Almost everywhere `U v` is the pullback of the identity-lattice
stabilizer in the global coordinates. The statement quantifies over
all such extensions. Local data indexed by `u` in these families can
be chosen arbitrarily.

Write `Q` for the local source parabolic of label `-e`, `B_M` for
`leviBorel` and `K_M = M ∩ U v`. At each `v ≠ u` take a binary coordinate
`z v` and Satake parameter `t v` as in `IsSphericalDatum`. For
`Φ = hK.parameterTwist φ λ`, `HasSphericalLeviSlices` requires
`HasSphericalEigencharacter` for right translation on the set

```
{ m ↦ Φ(y ι_v(m)) | y ∈ G(𝔸_K), y_v = 1 }.
```

In particular a nonzero `K_M`-fixed slice must exist. Each fixed slice
has the Hecke eigenvalues of the spherical function on `M` given on
`B_M K_M` by `chamberSatakeCharacter`. On `B_M` this character is

```
χ_(t v) δ_(B_M)^(1/2) δ_Q^(1/2).
```

The dependence on `λ` is in the coordinates `t v`. The two half
moduli enter in the formula for the character itself. The slices need
only satisfy the Hecke condition, which allows nontrivial representations
of `M`.

## Statement and relation to the local computation

There is a real `R` such that whenever `r.IsRegularParameter hA hT R λ`
and the slice hypotheses above hold for `t`, there are local scalars
`C v` away from `u` and a complex number `value` with the following
properties.

* `IsRegularSphericalValue` says that `C v` is the absolutely convergent
  integral of the normalized `U v`-spherical section and is also the
  value at zero of a continuation `IsSphericalChamberFactor` analytic
  at zero. Its variable is the chamber deformation, with zero
  corresponding to the specified `t v`.
* `HasProd` over the subtype of finite `v ≠ u` gives `value` as the
  limit of the finite products of `C v`.
* For every `x` with each such component in the image of `U v`,
  the finite integral away from `u` of `Φ(n x)` equals `value * Φ(x)`.

The reduction to a spherical integral works by writing the local
unipotent variable in `N_Q M U v` coordinates. Grouping its Levi
components into `K_M` double cosets gives Hecke sums on the slices.
Their eigenvalues are computed on the spherical section with the
specified character. Iterating at finitely many places and exhausting
the restricted product in the absolute convergence region gives the
Euler product. This explains the formulation of the input. The module
does not prove these analytic assertions. The comparison of the
two directions with the local normalizing factors is separate, in
`EvenOrthogonalSphericalNormalizationStatement`.
