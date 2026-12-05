# Spherical constituents of restricted similitude principal series

Module `Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingStatement`, namespace
`Langlands.Shimura.CentralSimpleUnitaryData`.

## Setting

`E` is a totally real field, `K / E` a CM quadratic extension and
`D : CentralSimpleUnitaryData E K A n` a central simple unitary datum: `A` is a central simple
`K`-algebra of dimension `n²`, finite over `ℚ`, with an involution of the second kind. The
similitude group `G` of `D` has points `g ∈ (S ⊗_ℚ A)ˣ` with `g g* = ν(g)` a scalar of `S`; the
unitary group `G₀ = D.rationalUnitaryGroupScheme` is the kernel of the multiplier `ν`, and
`D.unitaryLocalInclusion p : G₀(ℚ_p) → G(ℚ_p)` is the inclusion at a finite place `p` of `ℚ`.

A standard unramified chart `c : UnramifiedChart D.toSecondKindInvolution p n` (Library module
`Langlands.Shimura.Unitary.KottwitzChart`) is a family of isomorphisms
`K_w ⊗_K A ≅ M_n(K_w)`, one for each place `w` of `K` above `p`, in which the involution is
`θ(x)_w = J · c_w(x_{w̄})ᵀ · J` for ring homomorphisms `c_w : K_{w̄} → K_w` carrying integers to
integers (`J` the antidiagonal permutation matrix). In these coordinates:

- `c.level` is the subgroup of points with matrix coordinates in `∏_w GL_n(O_w)`, `c.borel` the
  upper triangular points and `c.torus` the diagonal points; `c.principalSeries ξ` is the
  unnormalized smooth induction from `c.borel` of a character `ξ` of `c.torus`, the functions
  `f` on `G(ℚ_p)` with `f(b g) = ξ(b) f(g)` that are invariant under right translation by an
  open subgroup; `c.IsUnramifiedCharacter ξ` says that `ξ` is trivial on `c.torus ∩ c.level`
  (Library module `Langlands.Shimura.Unitary.KottwitzPrincipalSeries`);
- `unitaryLevel c`, `unitaryBorel c` and `unitaryTorus c` are the preimages in `G₀(ℚ_p)` of
  `c.level`, `c.borel` and `c.torus`, `unitaryPrincipalSeries c ξ'` is the unnormalized smooth
  induction from `unitaryBorel c` of a character `ξ'` of `unitaryTorus c`, and
  `IsUnitaryUnramifiedCharacter c ξ'` says that `ξ'` is trivial on
  `unitaryTorus c ∩ unitaryLevel c` (Library module
  `Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange`).

For a place `w` of `K` above `p` and a position `k ∈ {0, …, n - 1}`, let `d_k` be the diagonal
matrix with entry `p` at position `k` of the place `w` and `1` elsewhere, and
`λ_{w,k}(p) = d_k θ(d_k)⁻¹`, a point of `unitaryTorus c` (`unitaryPositionPoint c w k`). The
base-change Satake parameter of `ξ'` at `w` is the multiset
`unitaryBaseChangeEigenvalues c ξ' w` of the `n` values
`ξ'(λ_{w,k}(p)) · √p^{f_w (n - 1 - 2k)}` (`f_w` the inertia degree of `w` over `p`, `√p` the
positive square root); that of a character `ξ` of `c.torus` is
`c.baseChangeEigenvalues ξ w`, the same values with `ξ` evaluated at the image of
`λ_{w,k}(p)` in `c.torus` (Library module `Langlands.Shimura.Unitary.KottwitzBaseChange`).

## Statement

`UnitaryRestrictedSphericalMatchingStatement D` is the following proposition. Let `p` be a
finite place of `ℚ` unramified in `K` (`IsUnramifiedAt p K`), `c` a standard unramified chart of
`G` at `p`, `ξ` a complex unramified character of `c.torus` and `ξ'` a complex unramified
character of `unitaryTorus c`. Let `τ` be a complex representation of `G₀(ℚ_p)` on a space `Y`
such that

1. `τ` has a nonzero vector fixed by `unitaryLevel c`
   (`Langlands.fixedVectors τ (unitaryLevel c) ≠ ⊥`);
2. `τ` is a subquotient of the restriction of `c.principalSeries ξ` to `G₀(ℚ_p)` along
   `D.unitaryLocalInclusion p`;
3. `τ` is a subquotient of `unitaryPrincipalSeries c ξ'`.

Here "subquotient" is `KottwitzUnramified.IsSubquotientOf`: some subrepresentation of the first
representation maps onto `τ` by an intertwining map. Then at every place `w` of `K` above `p`,
`unitaryBaseChangeEigenvalues c ξ' w = c.baseChangeEigenvalues ξ w`.

No irreducibility of `τ` is assumed.

## Origin

Clozel (*Représentations galoisiennes associées aux représentations automorphes autoduales de
`GL(n)`*, Publ. Math. IHÉS 73 (1991), §5.2) extends the descended representation `τ₀` of
`G₀(𝔸)` to an automorphic representation `τ` of the similitude group (Lemma 5.6, whose `τ`
contains `τ₀` in its restriction to `G₀(𝔸)`) and then compares their unramified components. On
printed p. 138, after the exact sequence of `L`-groups (5.17), the unramified Hecke algebra
homomorphism between `G` and `G₀` is compatible with this restriction; on pp. 139–140,
(5.19)–(5.24), the base change of an unramified component of `τ` is obtained by extending the
base change of the corresponding component of `τ₀`. The proposition is the local content of this
step in the coordinates of a standard unramified chart: a spherical constituent of `G₀(ℚ_p)`
common to the restriction of a similitude principal series and to a unitary principal series
determines the base-change parameter of the similitude character. This is a derived statement.

## Why it holds

Write `T`, `B`, `𝒦` for `c.torus`, `c.borel`, `c.level` and `T₀`, `B₀`, `𝒦₀` for their
preimages in `G₀(ℚ_p)`.

*The chart gives an unramified group.* Since `p` is unramified in `K`, `O_K ⊗ ℤ_p` is étale over
`ℤ_p`, and `c_w` is the completion of the conjugation of `K` (on scalar matrices the involution
is the conjugation). The involution `θ` preserves `∏_w M_n(O_w)`, so the equations
`g θ(g) = ν` over `ℤ_p` define a reductive group scheme whose `ℤ_p`-points are `𝒦` (and `𝒦₀`
for `ν = 1`): `𝒦` and `𝒦₀` are hyperspecial, and `B`, `T` (resp. `B₀`, `T₀`) are a Borel
subgroup and the centralizer of a maximal split torus, all defined over `ℤ_p`. Hence the
Iwasawa decompositions `G(ℚ_p) = B 𝒦` and `G₀(ℚ_p) = B₀ 𝒦₀` hold (Tits, *Reductive groups over
local fields*, Proc. Sympos. Pure Math. 33 (1979), Part 1, §3.3.2, printed p. 51, for the
decomposition with respect to a special maximal compact subgroup, and §3.8.1, printed p. 55, for
the characterization of hyperspecial subgroups by reductive models; Cartier, *Representations of
`p`-adic groups: a survey*, same volume, §3.5, printed pp. 139–140).

*`G(ℚ_p) = B · G₀(ℚ_p)`.* For `g ∈ 𝒦`, `ν(g)` and `ν(g)⁻¹` are coordinates of the integral
matrices `g θ(g)` and `θ(g⁻¹) g⁻¹`, so `ν(𝒦) ⊆ ℤ_p^×`. Conversely every `u ∈ ℤ_p^×` is `ν(t)`
for some `t ∈ T ∩ 𝒦`: in a pair `w ≠ w̄` put `u` on the diagonal at `w` and `1` at `w̄`; at an
inert `w = w̄` put `u` at positions `k < n - 1 - k` and `1` at `n - 1 - k`, and at the middle
position (odd `n`) a unit of `O_w` of norm `u` to the corresponding place of `E`, which exists
because the extension is unramified. With the Iwasawa decomposition,
`ν(G(ℚ_p)) = ν(B) ν(𝒦) = ν(B)`, so every `g` is `b g₀` with `ν(b) = ν(g)` and
`g₀ = b⁻¹ g ∈ G₀(ℚ_p)`.

*Restriction embeds the similitude principal series.* Restricting functions to `G₀(ℚ_p)` maps
`c.principalSeries ξ` into `unitaryPrincipalSeries c (ξ ∘ ι_T)`, where `ι_T : T₀ → T` is the
inclusion (`unitaryTorusInclusion c`): `B ∩ G₀(ℚ_p) = B₀`, the diagonal part of `b₀ ∈ B₀` is
the diagonal part of its image in `B` (`unitaryLocalInclusion_torusPart`), and invariance under
an open subgroup `U` of `G(ℚ_p)` gives invariance under the open subgroup `U ∩ G₀(ℚ_p)`. The map
is `G₀(ℚ_p)`-equivariant, and injective because `G(ℚ_p) = B · G₀(ℚ_p)`. A subquotient of a
subrepresentation is a subquotient, so by hypothesis 2, `τ` is a subquotient of
`unitaryPrincipalSeries c (ξ ∘ ι_T)`; the character `ξ ∘ ι_T` is unramified.

*Satake.* Let `χ₁ = (ξ ∘ ι_T) δ^{-1/2}` and `χ₂ = ξ' δ^{-1/2}`, `δ` the modulus character of
`B₀`; the unnormalized induction of `ξ ∘ ι_T` (resp. `ξ'`) is the normalized induction of `χ₁`
(resp. `χ₂`). By the Iwasawa decomposition of `G₀(ℚ_p)`, the `𝒦₀`-fixed vectors of an unramified
principal series form a line, on which the spherical Hecke algebra `ℋ(G₀(ℚ_p), 𝒦₀)` acts
through the Satake transform evaluated at the normalized character. Taking `𝒦₀`-fixed vectors is
exact on smooth complex representations (`𝒦₀` is compact open), so `τ^{𝒦₀}` is a subquotient of
each of these two lines; by hypothesis 1 it is a nonzero line on which `ℋ(G₀(ℚ_p), 𝒦₀)` acts
through both characters. By the Satake isomorphism of `ℋ(G₀(ℚ_p), 𝒦₀)` with the Weyl-invariant
part of the group algebra of `T₀ / (T₀ ∩ 𝒦₀)`, two unramified characters of `T₀` give the same
character of the Hecke algebra only if they are conjugate under the Weyl group `W₀` of `T₀` in
`G₀(ℚ_p)` (Cartier, §4.2, Theorem 4.1 and Corollary 4.2, printed pp. 146–149). So
`χ₁ = χ₂ ∘ Ad(ẇ)` for an element `ẇ` of the normalizer of `T₀`, which can be taken in `𝒦₀` (a
monomial matrix).

*Weyl invariance of the base-change parameter.* The factor `√p^{f_w (n - 1 - 2k)}` is
`δ^{-1/2}(λ_{w,k}(p))`: through the place `w` the factor of `G₀(ℚ_p)` above the place `v` of `E`
under `w` is `GL_n(K_w)` if `v` splits in `K`, and `U(n)` over `E_v` with
`K_w / E_v` unramified quadratic if `v` is inert; in both cases `δ(t)` is the normalized absolute
value on `E_v` of `∏_{i<j} t_i / t_j` for the diagonal entries `t_i` at `w`. If `v` splits, the
entries of `λ_{w,k}(p)` at `w` are `p` at position `k` and `1` elsewhere, giving
`|p^{n-1-2k}|_{E_v} = p^{-f_w (n - 1 - 2k)}`. If `v` is inert, the entry of `λ_{w,k}(p)` at
position `j` is `p^{e_j}` with `e_j = 1_{j = k} - 1_{j = n - 1 - k}` (the chart exponent of the
multiplier-zero cocharacter `positionCocharacter`). For `k ≠ n - 1 - k` this is `p` at `k`, `p⁻¹`
at `n - 1 - k` and `1` elsewhere, giving `|p^{2(n-1-2k)}|_{E_v} = p^{-f_w (n - 1 - 2k)}` since
`f_w = 2 f_v`. For the middle index `k = (n - 1) / 2` of odd `n` the two indicators cancel:
`λ_{w,k}(p)` is the identity, so `δ(λ_{w,k}(p)) = 1`, the factor `√p^{f_w (n - 1 - 2k)}` is `1`,
and every character takes the value `1` there. Hence
`unitaryBaseChangeEigenvalues c ξ' w` is the multiset of the values `χ₂(λ_{w,k}(p))`, and by the
Library theorem `unitaryBaseChangeEigenvalues_restrict`, `c.baseChangeEigenvalues ξ w` is the
multiset of the values `χ₁(λ_{w,k}(p))`. The Weyl group of the factor at `v` is `S_n`,
permuting the positions, if `v` splits, and the permutations of the pairs `{k, n - 1 - k}`
together with the exchanges inside a pair if `v` is inert; the exchange sends `λ_{w,k}(p)` to
`λ_{w,n-1-k}(p) = λ_{w,k}(p)⁻¹`, and the middle index of odd `n`, where `λ_{w,k}(p)` is the
identity, is fixed. In both cases `Ad(ẇ)` permutes the family
`(λ_{w,k}(p))_k` modulo `T₀ ∩ 𝒦₀`, on which the unramified characters are trivial. So the two
multisets coincide.

The module states the proposition and does not prove it.
