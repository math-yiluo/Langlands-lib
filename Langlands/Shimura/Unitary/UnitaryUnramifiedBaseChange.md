# Unramified base change at a good prime for the rational unitary group

Module `Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange`, namespace
`Langlands.Shimura.CentralSimpleUnitaryData`.

Let `D : CentralSimpleUnitaryData E K A n` be a central simple CM datum: `E` is a totally real
number field, `K` a totally imaginary quadratic extension of `E`, and `A` a central simple
`K`-algebra of degree `n` with an involution of the second kind. Let
`G₀ = D.rationalUnitaryGroupScheme` be its unitary group over `ℚ`, and `G` the similitude group
of the same involution. Let `p` be a finite place of `ℚ` and
`c : UnramifiedChart D.toSecondKindInvolution p n` a standard unramified chart at `p` (module
`KottwitzChart`). In the coordinates of `c`, `ℚ_p ⊗ A ≅ ∏_{w | p} M_n(K_w)`, the product over the
places `w` of `K` above `p`, and the involution is `θ(x)_w = J · c_w(x_{w̄})ᵀ · J` with `J` the
antidiagonal matrix and `w̄` the conjugate place.

The module restricts the chart to `G₀(ℚ_p) = PlaceGroupPoints ℚ G₀ (.inr p)`. It defines the
hyperspecial subgroup, the Borel subgroup and the diagonal torus of `G₀(ℚ_p)` in the chart, the
unramified principal series of `G₀(ℚ_p)`, the base-change Satake parameters of an unramified
character of the torus at the places of `K` above `p`, and the relation

`IsUnramifiedBaseChange c τ π`: the complex representation `τ` of `G₀(ℚ_p)` is unramified for
the hyperspecial subgroup of the chart `c` and is associated by base change to the family
`π = (π_u)_{u | p}` of local components of `GL_n` at the places `u` of `K` above `p`.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`; PDF page = printed page − 95.
  Proposition 4.11(i), printed p. 129: "Si `v ∉ S`, la représentation `τ_v` est non ramifiée et
  associée par changement de base à `(τ_c)_v`." Here `τ` is a representation of the unitary
  group `U` over the totally real field `F`, and `τ_c` one of the multiplicative group of the
  division algebra over the CM field `F_c`. The proof (printed pp. 129–130) makes the relation
  precise. For `v ∉ S` and `w | v`, the spherical Hecke algebra
  `ℋ_w = ℋ(U(F_{c,w}), U(𝒪_{c,w}))` acts on the unramified vector of an unramified
  representation `η_w` by a character `φ_w ↦ φ_w^∨(t_{η,w})` (p. 129), and there is
  "l'homomorphisme de changement de base
  `b : ℋ_{c,v} = ⊗_{w | v} ℋ_{c,w} → ℋ_v = ℋ(U(F_v), U(𝒪_v))`" (p. 130, before (4.21)). The
  proof ends (p. 130) with a representation `τ`, unramified for `v ∉ S`, such that
  `bφ_v^∨(t_{τ,v}) = ∏_{w | v} φ_w^∨(t_{τ_c,w})`, and "la seconde condition implique la partie
  (i) de la proposition". So `τ_v` is associated to `(τ_c)_v` when the character of `ℋ_{c,v}`
  given by `(τ_c)_v` is the character of `ℋ_v` given by `τ_v`, composed with `b`. The
  subgroups `U(𝒪_v)` and `U(𝒪_{c,w})` are the integral points for fixed integral structures:
  fixed hyperspecial subgroups.
- L. Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), source
  `clozel-1990-fundamental-lemma-stable-base-change`, SHA-256
  `05ca039ff13a9b502d218e542e582ff192d6d46ba34546623bef7d017f6800b8`; PDF page = printed page −
  254. The base change map `b` between spherical Hecke algebras of an unramified group is
  introduced on printed p. 255. Printed p. 273 (§4): base change commutes with the constant
  terms along parabolic subgroups, and on the minimal Levi subgroup `M₀` it is the map dual to
  composition of unramified characters with the norm ("the desired effect of the maps on
  unramified characters"). Printed p. 278 (§5.1, proof of Lemma 5.1): the "abelian base
  change" of `M₀` "determines a map between the spectra of these algebras (≡ unramified
  characters)", which is equivariant for the Weyl groups and "in turn determines by duality the
  map `b`". So for an unramified extension of fields, the unramified representation with
  Satake parameter `χ` has base change the unramified representation with Satake parameter
  `χ ∘ N`, where `N` is the norm of the minimal Levi subgroup and both parameters are
  unitarily normalized (the constant term carries the factor `δ^{1/2}`).
- P. Cartier, *Representations of p-adic groups: a survey*, in *Automorphic Forms,
  Representations and L-Functions*, Proc. Sympos. Pure Math. 33, part 1 (1979), source
  `cartier-1979-representations-padic-groups`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`. Definition 3.1 (printed
  p. 136): the unramified principal series `I(χ)`, normalized by `δ^{1/2}`. Definition 4.2
  (printed p. 150): spherical representations. §4.4 (printed pp. 151–152): every spherical
  representation, for a fixed hyperspecial subgroup, is the unique spherical Jordan–Hölder
  constituent of some `I(χ)`, and `χ` is determined up to the Weyl group.

Clozel's `F`, `F_c`, `(D, *)` and `U` are `E`, `K`, `A` with its involution, and the unitary
group over `E` whose restriction of scalars to `ℚ` is `G₀`. A place `v` of `E` above `p` is a
conjugation orbit `{w, w̄}` of places of `K` above `p`, and
`G₀(ℚ_p) = ∏_{v | p} U(E_v)`. This module treats all places above `p` at once.

## The subgroups of `G₀(ℚ_p)` in the chart

The inclusion `D.unitaryLocalInclusion p : G₀(ℚ_p) →* G(ℚ_p)` of the module
`UnitaryLocalPoints` is injective with image the similitudes of multiplier one.

- `unitaryLocalLift p g hg` is the point of `G₀(ℚ_p)` under a local similitude `g` of
  multiplier one; `unitaryLocalInclusion_lift` says that the inclusion sends it back to `g`.
  `unitaryLocalInclusion_multiplier` says that the image of every point has multiplier one.
- `unitaryLevel c`, `unitaryBorel c` and `unitaryTorus c` are the preimages under the
  inclusion of the level `c.level`, the Borel subgroup `c.borel` and the torus `c.torus` of
  the chart (`KottwitzChart`, `KottwitzPrincipalSeries`). They consist of the points of
  `G₀(ℚ_p)` whose matrix coordinates are, respectively, integral with integral inverse, upper
  triangular, and diagonal (`mem_unitaryLevel`, `mem_unitaryBorel`, `mem_unitaryTorus`;
  `unitaryTorus_le_unitaryBorel`).
- `unitaryTorusLift c t ht` is the point of `unitaryTorus c` under a point `t` of multiplier
  one of the torus of the chart (`unitaryLocalInclusion_torusLift`).
  `unitaryBorelInclusion c : unitaryBorel c →* c.borel` and
  `unitaryTorusInclusion c : unitaryTorus c →* c.torus` are the restrictions of the inclusion.
- `unitaryTorusProjection c : unitaryBorel c →* unitaryTorus c` takes the diagonal part: it is
  the published `UnramifiedChart.torusProjection` of the image, which has multiplier one
  because the projection of the chart keeps the multiplier (`unitaryTorusPart`,
  `unitaryLocalInclusion_torusPart`). It is the identity on the torus
  (`unitaryTorusProjection_of_mem_torus`).

In the coordinates of the chart, a place `v` of `E` above `p` that splits in `K` as `{w, w̄}`
with `w ≠ w̄` contributes the factor `GL_n(K_w)`, embedded by
`ι_w(x) = (x at w, θ(x)⁻¹ at w̄)`. Since `θ` exchanges `w` and `w̄` and is transposition
conjugated by the antidiagonal matrix, `ι_w` carries upper triangular matrices to upper
triangular coordinates at both places and `diag(t_0, …, t_{n-1})` to
`diag(t_{n-1}⁻¹, …, t_0⁻¹)` at `w̄`. A place `v` with `w = w̄` contributes the unitary group
`{x ∈ GL_n(K_w) : x θ(x) = 1}` of the antidiagonal Hermitian form for `K_w / E_v`, with its
upper triangular Borel subgroup and its diagonal torus. `unitaryLevel c` is the product of the
`GL_n(𝒪_w)` and of the stabilizers of the standard lattice `𝒪_w^n`, which is self-dual for
the antidiagonal form. When `p` is unramified in `K` these are hyperspecial subgroups. This
module does not prove that `unitaryLevel c` is compact or open.

**Which hyperspecial subgroup.** For `n` even and `w = w̄`, the unitary group has two
conjugacy classes of hyperspecial subgroups, exchanged by similitudes whose multiplier has odd
valuation. Conjugating a chart by such a similitude gives another standard chart, whose
`unitaryLevel` is in the other class. All notions of this module are relative to the given
chart `c`: "unramified" means "with a nonzero vector fixed by `unitaryLevel c`".

## Unramified characters and the principal series

- `IsUnitaryUnramifiedCharacter c ξ`: the character `ξ : unitaryTorus c →* kˣ` is trivial on
  the points of the torus that lie in `unitaryLevel c`.
- `unitaryBorelLine c ξ` is the line on which `b ∈ unitaryBorel c` acts by
  `ξ(unitaryTorusProjection c b)` (`unitaryBorelLine_apply`).
- `unitaryPrincipalSeries c ξ`, over a field `Ω`, is the published smooth induction
  `Induction.smoothInduced` of this line from `unitaryBorel c`: the functions `f` on
  `G₀(ℚ_p)` with `f(b g) = ξ(b) f(g)` that are invariant under right translation by an open
  subgroup, with `G₀(ℚ_p)` acting by right translation. The topology is the published
  topology of `PlaceGroupPoints` (evaluation of regular functions). This is the unnormalized
  induction. Cartier's normalized `I(χ)` is `unitaryPrincipalSeries c (χ δ^{1/2})`, with `δ`
  the modulus character of the Borel subgroup; equivalently, `unitaryPrincipalSeries c ξ` is
  the normalized principal series of `χ = ξ δ^{-1/2}`. The same convention is used for the
  similitude group in `KottwitzPrincipalSeries` (`UnramifiedChart.principalSeries`).

## Base-change Satake parameters

Let `w` be a place of `K` above `p` and `k : Fin n` a position, numbered from `0`.

- `unitaryCocharPoint c m hm` is the point `λ(p)` of `unitaryTorus c` attached to a
  cocharacter `m` of the torus of the chart with multiplier exponent zero
  (`localCocharacters`, `UnramifiedChart.cocharHom` of `KottwitzPrincipalSeries`): its matrix
  coordinates are `diag(p^{m(w, k)})` (`unitaryLocalInclusion_cocharPoint`).
- `unitaryPositionPoint c w k` is `λ_{w,k}(p)` for the published cocharacter
  `positionCocharacter E p n w k`, which has exponent `+1` at `(w, k)`, exponent `−1` at
  `(w̄, rev k)` and multiplier exponent zero (`positionCocharacter_snd`,
  `unitaryLocalInclusion_positionPoint`). If `d` is the diagonal matrix with entry `p` at
  position `k` of the place `w` and `1` elsewhere, then `θ(d)` has entry `p` at position
  `rev k` of `w̄`, so `λ_{w,k}(p) = d · θ(d)⁻¹`. For `w ≠ w̄` this is `ι_w(d)`. For `w = w̄` it
  is the norm `d · θ(d)⁻¹` of base change for `K_w / E_v`. In both cases it is the image
  `N_w(d)` of `d` under the norm map `N_w(t) = t · θ(t)⁻¹` from the diagonal torus of
  `GL_n(K_w)` to the diagonal torus of `G₀(ℚ_p)`.
- `unitaryPositionValue c s ξ w k = ξ(λ_{w,k}(p)) · s^{f_w (n − 1 − 2k)}`, for a square root
  `s` of `p` in the coefficient field (`SqrtPrime`) and `f_w` the inertia degree of `w` over
  `p` (`inertiaDegree`). The factor is `δ^{-1/2}(λ_{w,k}(p))`, so the value is `χ(N_w(d))`
  for the unitarily normalized character `χ = ξ δ^{-1/2}`. This is checked as follows, with
  `q_w = p^{f_w}` the residue cardinality of `K_w` when `w` is unramified over `p`.
  - `w ≠ w̄`: on the factor `GL_n(K_w)`, `δ(diag(t_0, …, t_{n-1})) = ∏_k |t_k|_w^{n − 1 − 2k}`,
    so `δ^{-1/2}(ι_w(d)) = q_w^{(n − 1 − 2k)/2} = s^{f_w (n − 1 − 2k)}`.
  - `w = w̄`: the Lie algebra of the unipotent radical of the Borel subgroup of the unitary
    group is an `E_v`-form of the strictly upper triangular matrices over `K_w`, so
    `δ(t) = |∏_{i<j} t_i / t_j|_{E_v}`. At `t = λ_{w,k}(p)` the product is `p^{2(n − 1 − 2k)}`,
    and `|p|_{E_v} = q_v^{-1}` with `q_w = q_v²`, so again
    `δ^{-1/2}(λ_{w,k}(p)) = q_w^{(n − 1 − 2k)/2} = s^{f_w (n − 1 − 2k)}`.
- `unitaryBaseChangeEigenvalues c ξ w : Langlands.Unramified.Eigenvalues n`, for
  `ξ : unitaryTorus c →* ℂˣ`, is the multiset of the values
  `unitaryPositionValue c (complexSqrtPrime p) ξ w k`, `k = 0, …, n − 1`, for the positive
  square root of `p` (`complexSqrtPrime`, `symOfFn` of `KottwitzBaseChange`). It is the
  multiset `{χ(N_w(d_k))}` of the values of `χ ∘ N_w` at the diagonal matrices `d_k` with one
  entry `p`. When `p` is unramified in `K`, `p` is a uniformizer of `K_w`, and this is the
  Satake parameter, in the published normalization of `GL_n` spectra, of the unramified
  representation of `GL_n(K_w)` attached to the unramified character `χ ∘ N_w` of its
  diagonal torus. The module does not assume that `p` is unramified in `K`; without it the
  multiset is still defined but has no such interpretation.
- `unitaryPositionPoint_placeConj`, `unitaryPositionValue_placeConj`,
  `unitaryBaseChangeEigenvalues_placeConj`: `λ_{w̄, rev k}(p) = λ_{w,k}(p)⁻¹`, hence the
  parameter at `w̄` consists of the inverses of the parameter at `w`. This is the conjugate
  self-duality `π_{w̄} ≅ π_w^∨` of a base change from a unitary group.
- `unitaryPositionValue_restrict`, `unitaryBaseChangeEigenvalues_restrict`: for a character
  `ξ` of the torus of the similitude group, the parameters of its restriction
  `ξ.comp (unitaryTorusInclusion c)` are the published
  `UnramifiedChart.positionValue` and `UnramifiedChart.baseChangeEigenvalues` of `ξ`
  (`KottwitzPrincipalSeries`, `KottwitzBaseChange`). The base-change parameters of the
  similitude group are thus those of the unitary group.

## The relation `IsUnramifiedBaseChange`

Here `n = r + 1`. Let `τ` be a complex representation of `G₀(ℚ_p)` and, for every place `u`
of `K` above `p`, let `π u : Langlands.Automorphic.LocalRealization K (r + 1) u` be a local
component of `GL_n` at `u`. `IsUnramifiedBaseChange c τ π` says:

1. `τ` has a nonzero vector fixed by `unitaryLevel c`;
2. there is a character `ξ : unitaryTorus c →* ℂˣ` with `IsUnitaryUnramifiedCharacter c ξ`
   such that
   - `τ` is a subquotient of `unitaryPrincipalSeries c ξ` (`IsSubquotientOf` of
     `KottwitzPrincipalSeries`), and
   - for every `u`, `(π u).HasSphericalHeckeSpectrum (unitaryBaseChangeEigenvalues c ξ u)`
     (`LocalSphericalHecke`): `π u` has a nonzero vector fixed by `GL_n(𝒪_u)`, and the standard
     double-coset operator of `diag(ϖ^{(i)}, 1^{(n − i)})` acts on the fixed vectors by
     `√q_u^{i(n − i)} e_i(s)`, where `s = unitaryBaseChangeEigenvalues c ξ u` and `e_i` is the
     `i`-th elementary symmetric function.

The relation does not require `τ` or the `π u` to be irreducible or admissible; statements
that use it impose these conditions.

**Comparison with Clozel's relation.** Suppose `p` is unramified in `K`, `τ` is irreducible
and admissible, and the `π u` are irreducible and admissible. Write `χ = ξ δ^{-1/2}`.

- Conditions 1 and 2 on `τ` say that `τ` is a `unitaryLevel c`-spherical constituent of the
  normalized principal series `I(χ)`. By Cartier §4.4 this determines `χ` up to the Weyl
  group, and the character by which the spherical Hecke algebra of `unitaryLevel c` acts on
  the fixed vectors of `τ` is the one with Satake parameter `χ`.
- By the published comparison `Langlands.Unramified.sphericalHeckeComparison` and
  `LocalRealization.hasSphericalHeckeSpectrumClass_iff`, an irreducible admissible local
  component has spherical Hecke spectrum `s` exactly when it is a spherical subquotient of
  the normalized principal series of `GL_n(K_u)` induced from the upper triangular Borel
  subgroup and unramified characters whose values at a uniformizer enumerate `s`
  (`Langlands.Unramified.HasSphericalSpectrum`). So the condition on `π u` says that `π u` is
  the spherical constituent of the normalized principal series of the unramified character
  `χ ∘ N_u`, whose value at `d_k` is `χ(N_u(d_k))`.
- At a place `v` of `E` with `w = w̄`, the extension `K_w / E_v` is an unramified quadratic
  extension of fields and `b` is the base change map of Clozel 1990 for the unitary group
  over `E_v`. By pp. 273 and 278 there, `b` is dual to `χ ↦ χ ∘ N` on unitarily normalized
  Satake parameters, `N` being the norm of the minimal Levi subgroup, here
  `N_w(t) = t · θ(t)⁻¹`. At a place `v = {w, w̄}` with `w ≠ w̄`, `K ⊗_E E_v = K_w × K_w̄`, the
  maps `ι_w` and `ι_{w̄}` identify `ℋ_w` and `ℋ_{w̄}` with `ℋ_v`, and `b` is the convolution product of
  these identifications; it is dual to `χ ↦ (χ ∘ N_w, χ ∘ N_{w̄})` with `N_w = ι_w` on the
  diagonal torus. In both cases the character of `⊗_{w | v} ℋ_w` on the spherical vectors of
  `(π_w)_{w | v}` is the character of `ℋ_v` on the spherical vector of `τ_v` composed with
  `b`. This is the relation of Proposition 4.11(i) and (4.21) of Clozel 1991.

In particular the relation implies the following elementary form: there is an unramified
character `χ` of the diagonal torus of `G₀(ℚ_p)` such that `τ` is the constituent of the
normalized principal series `I(χ)` that is unramified for `unitaryLevel c`, and each `π u` is
a constituent of the normalized principal series of `χ ∘ N_u`. The relation is stronger in one
respect: it requires `π u` to be the spherical constituent, as in Clozel's relation, where
`b` compares the actions on the unramified vectors. At a split place `v = {w, w̄}`, `w ≠ w̄`,
it says that `π_w` and the representation `τ_v ∘ ι_w` of `GL_n(K_w)` are unramified with the
same Satake parameter.

## Scope and provenance

The definitions are a derived, concrete presentation of Clozel's relation for the charts of
`KottwitzChart`. The module proves the algebraic statements listed above. It does not prove:
that `unitaryLevel c` is a compact open subgroup; the existence of a principal-series
parameter of a spherical representation or its uniqueness up to the Weyl group (Cartier §4.4);
the Satake isomorphism or the existence of the homomorphism `b`; any base-change theorem.
The three bullet points of the comparison above are explanations from the cited sources and
published results, not theorems of this module.

Formal dependencies: `Langlands.Shimura.Unitary.UnitaryLocalPoints`
(`unitaryLocalInclusion`, `unitaryLocalPointsEquiv`),
`Langlands.Shimura.Unitary.KottwitzBaseChange` and, through it,
`KottwitzPrincipalSeries` and `KottwitzChart` (`UnramifiedChart`, `level`, `borel`, `torus`,
`torusProjection`, `cocharHom`, `positionCocharacter`, `SqrtPrime`, `complexSqrtPrime`,
`symOfFn`, `IsSubquotientOf`), `Langlands.Automorphic.LocalSphericalHecke`
(`LocalRealization.HasSphericalHeckeSpectrum`), and
`Langlands.Representation.Induction.Definitions` (`smoothInduced`).
