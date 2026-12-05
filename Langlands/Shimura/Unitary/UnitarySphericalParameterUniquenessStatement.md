# Spherical subquotients of unramified principal series of the unitary group

Module `Langlands.Shimura.Unitary.UnitarySphericalParameterUniquenessStatement`, namespace
`Langlands.Shimura.CentralSimpleUnitaryData`.

## Setting

`E` is a totally real field, `K / E` a CM quadratic extension and
`D : CentralSimpleUnitaryData E K A n` a central simple unitary datum: `A` is a central simple
`K`-algebra of dimension `n²`, finite over `ℚ`, with an involution of the second kind. The
unitary group `G₀ = D.rationalUnitaryGroupScheme` has points `g ∈ (S ⊗_ℚ A)ˣ` with `g g* = 1`,
and `D.unitaryLocalInclusion p : G₀(ℚ_p) → G(ℚ_p)` is its inclusion in the similitude group at a
finite place `p` of `ℚ`.

A standard unramified chart `c : UnramifiedChart D.toSecondKindInvolution p n` (Library module
`Langlands.Shimura.Unitary.KottwitzChart`) is a family of isomorphisms
`K_w ⊗_K A ≅ M_n(K_w)`, one for each place `w` of `K` above `p`, in which the involution is
`θ(x)_w = J · c_w(x_{w̄})ᵀ · J` for ring homomorphisms `c_w : K_{w̄} → K_w` carrying integers to
integers (`J` the antidiagonal permutation matrix). In these coordinates (Library module
`Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange`):

- `unitaryLevel c`, `unitaryBorel c` and `unitaryTorus c` are the points of `G₀(ℚ_p)` whose
  matrix coordinates are integral with integral inverse, upper triangular, and diagonal;
- `unitaryPrincipalSeries c ξ` is the unnormalized smooth induction from `unitaryBorel c` of a
  character `ξ` of `unitaryTorus c`: the functions `f` on `G₀(ℚ_p)` with `f(b g) = ξ(b) f(g)`
  (`ξ(b)` the value of `ξ` at the diagonal part of `b`) that are invariant under right
  translation by an open subgroup, with `G₀(ℚ_p)` acting by right translation;
- `IsUnitaryUnramifiedCharacter c ξ` says that `ξ` is trivial on
  `unitaryTorus c ∩ unitaryLevel c`.

For a place `w` of `K` above `p` and a position `k ∈ {0, …, n - 1}`, let `d_k` be the diagonal
matrix with entry `p` at position `k` of the place `w` and `1` elsewhere, and
`λ_{w,k}(p) = d_k θ(d_k)⁻¹`, a point of `unitaryTorus c` (`unitaryPositionPoint c w k`). The
base-change Satake parameter of `ξ` at `w` is the multiset `unitaryBaseChangeEigenvalues c ξ w`
of the `n` values `ξ(λ_{w,k}(p)) · √p^{f_w (n - 1 - 2k)}`, with `f_w` the inertia degree of `w`
over `p` and `√p` the positive square root.

## Statement

`UnitarySphericalParameterUniquenessStatement D` is the following proposition. Let `p` be a
finite place of `ℚ` unramified in `K` (`IsUnramifiedAt p K`), `c` a standard unramified chart at
`p`, and `ξ₁`, `ξ₂` complex unramified characters of `unitaryTorus c`. Let `τ` be a complex
representation of `G₀(ℚ_p)` on a space `Y` such that

1. `τ` has a nonzero vector fixed by `unitaryLevel c`
   (`Langlands.fixedVectors τ (unitaryLevel c) ≠ ⊥`);
2. `τ` is a subquotient of `unitaryPrincipalSeries c ξ₁`;
3. `τ` is a subquotient of `unitaryPrincipalSeries c ξ₂`.

Here "subquotient" is `KottwitzUnramified.IsSubquotientOf`: some subrepresentation of the first
representation maps onto `τ` by an intertwining map. Then at every place `w` of `K` above `p`,
`unitaryBaseChangeEigenvalues c ξ₁ w = unitaryBaseChangeEigenvalues c ξ₂ w`.

No irreducibility of `τ` and no smoothness of `τ` is assumed.

## Origin

This is the uniqueness half of the classification of spherical representations by the Satake
isomorphism, for the unramified group `G₀` over `ℚ_p`, read in the coordinates of the chart
(Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos. Pure Math. 33, Part 1
(1979)). Theorem 4.1 and Corollary 4.2 of §4.2 (printed pp. 148–149) identify the unramified
characters of the spherical Hecke algebra with the unramified characters of the torus modulo
the Weyl group; by properties (d) and (b) of §4.4 (printed p. 152), the normalized unramified
principal series `I(χ)` has exactly one spherical Jordan–Hölder constituent, the spherical
representation `π_χ`, and `π_χ ≅ π_{χ'}` exactly when `χ' = w · χ` for an element `w` of the
Weyl group. The proposition is a derived statement: it reads these facts for the unnormalized
principal series `unitaryPrincipalSeries c ξ` (normalized character `ξ δ^{-1/2}`), for
subquotients that need not be irreducible, and translates the Weyl orbit of an unramified
character into the multisets `unitaryBaseChangeEigenvalues`.

## Why it holds

Write `T₀`, `B₀`, `𝒦₀` for `unitaryTorus c`, `unitaryBorel c` and `unitaryLevel c`.

*The chart gives an unramified group.* Since `p` is unramified in `K`, `c_w` is the completion of
the conjugation of `K`, and the equations `g θ(g) = 1` over `∏_w M_n(O_w)` define a reductive
group scheme over `ℤ_p` with `ℤ_p`-points `𝒦₀`. So `𝒦₀` is a hyperspecial maximal compact open
subgroup, `B₀` is a Borel subgroup and `T₀` the centralizer of a maximal split torus, and the
Iwasawa decomposition `G₀(ℚ_p) = B₀ 𝒦₀` holds (Tits, *Reductive groups over local fields*, same
volume, §3.3.2, printed p. 51, and §3.8.1, printed p. 55). Through the places above `p`, `G₀(ℚ_p)`
is a product over the places `v` of `E` above `p` of `GL_n(K_w)` if `v` splits in `K` and of a
quasi-split unitary group `U(n)` over `E_v` attached to the unramified quadratic extension
`K_w / E_v` if `v` is inert.

*Hecke characters.* Let `χᵢ = ξᵢ δ^{-1/2}`, `δ` the modulus character of `B₀`; the unnormalized
induction of `ξᵢ` is the normalized induction of `χᵢ`. By the Iwasawa decomposition the
`𝒦₀`-fixed vectors of `unitaryPrincipalSeries c ξᵢ` form a line, on which the spherical Hecke
algebra `ℋ(G₀(ℚ_p), 𝒦₀)` acts through the Satake transform evaluated at `χᵢ`. Taking
`𝒦₀`-fixed vectors is exact on smooth complex representations because `𝒦₀` is compact open, and
the subrepresentations of the principal series in hypotheses 2 and 3 are smooth. So the nonzero
space `τ^{𝒦₀}` of hypothesis 1 is a quotient of a subspace of each of the two lines: it is a
line on which `ℋ(G₀(ℚ_p), 𝒦₀)` acts through both characters. By the Satake isomorphism of
`ℋ(G₀(ℚ_p), 𝒦₀)` with the Weyl-invariant part of the group algebra of `T₀ / (T₀ ∩ 𝒦₀)`, two
unramified characters of `T₀` give the same character of the Hecke algebra only if they are
conjugate under the Weyl group `W₀` of `T₀` in `G₀(ℚ_p)` (Cartier, §4.2). So `χ₁ = χ₂ ∘ Ad(ẇ)`
for an element `ẇ` of the normalizer of `T₀` in `𝒦₀` (a monomial matrix).

*Weyl invariance of the base-change parameter.* The factor `√p^{f_w (n - 1 - 2k)}` is
`δ^{-1/2}(λ_{w,k}(p))`: `δ(t)` is the normalized absolute value on `E_v` of `∏_{i<j} t_i / t_j`
for the diagonal entries `t_i` at `w`. If `v` splits, the entries of `λ_{w,k}(p)` at `w` are `p`
at position `k` and `1` elsewhere, giving `|p^{n-1-2k}|_{E_v} = p^{-f_w (n - 1 - 2k)}`. If `v` is
inert and `k ≠ n - 1 - k`, they are `p` at `k`, `p⁻¹` at `n - 1 - k` and `1` elsewhere, giving
`|p^{2(n-1-2k)}|_{E_v} = p^{-f_w (n - 1 - 2k)}` since `f_w = 2 f_v`; for the middle index
`k = (n - 1) / 2` of odd `n`, `λ_{w,k}(p)` is the identity and the factor is `1`. Hence
`unitaryBaseChangeEigenvalues c ξᵢ w` is the multiset of the values `χᵢ(λ_{w,k}(p))`. The Weyl
group of the factor at `v` is `S_n`, permuting the positions, if `v` splits, and is generated by
the permutations of the pairs `{k, n - 1 - k}` and the exchanges inside a pair if `v` is inert;
an exchange sends `λ_{w,k}(p)` to `λ_{w,n-1-k}(p)`, and the middle index of odd `n` is fixed. In
both cases `Ad(ẇ)` permutes the family `(λ_{w,k}(p))_k` modulo `T₀ ∩ 𝒦₀`, on which `χ₁` and `χ₂`
are trivial (`ξᵢ` by hypothesis, `δ` because `T₀ ∩ 𝒦₀` is compact). So the two multisets
coincide.

The module states the proposition and does not prove it.
