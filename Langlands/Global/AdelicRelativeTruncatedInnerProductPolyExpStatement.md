# Inner products of relatively truncated forms on standard Levi subgroups

`Langlands.Global.RelativeTruncatedInnerProductPolyExpStatement` states Lapid's formula (11) for
each Levi `M_Q` of a standard parabolic `Q`, using relative truncation on the ambient adelic group.

## Exponents

Let `𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` be the family determined by the
maximal split torus `i` and the generic cocharacter `ν`. Write `P_S = 𝓕.P S` and `𝔞₀ = V T`,
where `T` is the torus in Lean and `t` is the truncation parameter. For the set `J = Δ₀^Q` of
simple roots of `M_Q` and the complex character parameters `x, y` of `P_S`, the real-linear form
`relativeTruncatedInnerProductExponent F i ν hG hi hν D J S x y` is

`t ↦ ⟨x + ȳ − 2ρ_S, (t − t_Q)_S⟩`.

Here `t_Q = ArthurRelative.levelProjection hG hi ν D J t` is the projection to `𝔞_Q` along
`𝔞₀^Q`. The map `(·)_S = toCharacterDual F i ν S.1` sends a vector in `𝔞₀` to the real
character dual of `P_S` by evaluating the restrictions of its characters to the torus.
The pairing is `complexParameterPairing F P_S`, the bar is `parameterConj F P_S`, and
`ρ_S = halfModulusParameter F P_S` is half the parameter of the adjoint determinant character
of `P_S`. The family supplies the affine and finite-type instances.

The labels in `HasPolynomialOrbit` are unnormalized. Lapid's labels at `P_S` are
`x − ρ_S` and `y − ρ_S`. Adding the first to the conjugate of the second gives
`x + ȳ − 2ρ_S`, since `ρ_S` is real. On `𝔞_{P_S}^Q` the half-modulus of `P_S` agrees
with that of `P_S ∩ M_Q` in `M_Q`. The difference comes from `U_Q` and vanishes on this
subspace. The cutoff `τ̂_{P_S}^Q` depends only on the `𝔞_{P_S}^Q` component, so the
relative truncation depends on `t` through `t^Q = t − t_Q`. Composing the exponents with
this projection gives forms on all of `𝔞₀`.

## Quantifiers and integral

Fix a number field `F`, a connected reductive `G`, the maximal split torus and generic
cocharacter, the reflection data `D`, and the bijectivity `hρ` of real character restriction from
the minimal standard parabolic to the torus. The subgroup `K` satisfies the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. It is maximal compact, satisfies
Iwasawa decomposition for the minimal standard parabolic (`hK₀`) and for every standard
parabolic, and is compatible with the positive torus of every algebraic Siegel setup. The
statement also fixes the closed matrix embedding `rho` and the smooth structure `hsmooth`.

There is `c₀ : ℝ` such that for every `b, n : ℕ` there is a budget `l : ℕ`. These choices
apply to every `SQ ⊆ simpleFinset ν hG hi` with `Q = 𝓕.finsetIndex SQ`, every Haar measure `μM`
on `M_Q(𝔸)¹`, and all forms `φ, ψ` satisfying `𝓕.IsAutomorphicOn hsmooth K_∞ rho Q` with
`K_∞ = K ∩ G(F_∞)`. The quotient measure `μMQ` is induced by `μM` on `M_Q(F) \ M_Q(𝔸)¹`.

For each `S ≤ Q`, the input expansions are
`𝓕.constantTerm S φ = ∑_{j < k S} f S j` and
`𝓕.constantTerm S ψ = ∑_{j' < k' S} f' S j'`, with `k S, k' S ≤ b`.
The summands satisfy `𝓕.HasPolynomialOrbit S (lam S j) n (f S j)` and
`𝓕.HasPolynomialOrbit S (lam' S j') n (f' S j')`. This bounds the degree of each
positive-split-component orbit after division by its character, uniformly in the base point
of the orbit. The expansions allow repeated labels, zero summands, and cancellation.

The set `A` consists of the forms
`relativeTruncatedInnerProductExponent F i ν hG hi hν D SQ S (lam S j) (lam' S j')`
for every `S ≤ Q` and pair of summands along that `S`. For every `g ∈ G(𝔸)` there is a
function `P : V T → ℂ` with `IsPolyExpWithin A l P` such that

`∫_{M_Q(F) \ M_Q(𝔸)¹} Λ^{t,Q} φ(m g) · conj(Λ^{t,Q} ψ(m g)) dμMQ(m) = P t`

whenever `α(t) > c₀` for every simple relative root of `G`. Here `Λ^{t,Q}` is
`relativeTruncation hG hi D hK₀ hρ SQ t`, and `m g` uses the image of a representative of the
quotient point under the Levi embedding `𝓕.l Q ≫ 𝓕.p Q`. The condition `IsPolyExpWithin A l P`
bounds the sum of the polynomial degrees plus one per term by `l`, with each exponent in `A`.
With the ambient data fixed, `c₀` is common to all bounds, Levis, measures, forms, expansions
and translates. Only `b` and `n` further enter the choice of `l`.

## Relation to formula (11)

Apply Iwasawa decomposition for `Q` to write `g = u m₁ a k`, with `u ∈ U_Q(𝔸)`,
`m₁ ∈ M_Q(𝔸)¹`, `a` in the positive split center of `M_Q`, and `k ∈ K`. Left invariance
under `U_Q(𝔸)` removes `u` from each relatively truncated function. Right translation by
`m₁` on the Levi quotient preserves the measure. The remaining functions are obtained by
applying Arthur's truncation on `M_Q` with parameter `t^Q` to `m ↦ φ(m a k)` and
`m ↦ ψ(m a k)`. Indeed, for each `R ⊆ Q` the relative sum uses the rational cosets of
`R ∩ M_Q` in `M_Q`, and the relative height cutoff reads the Levi height. The constant
terms along `R ∩ M_Q` are the restrictions of `φ_R` and `ψ_R` to `m a k`, so the
given expansions supply their exponents. This identifies the integral of the slices
`m ↦ Λ^{t,Q} φ(m g)` and `m ↦ Λ^{t,Q} ψ(m g)` with the integral in (11) on `M_Q`.
For `Q = G` and `g = 1`, the identification `M_G(F) \ M_G(𝔸)¹ ≃ G(F) \ G(𝔸)¹`
and transport of the Haar measure give (11) on `G` itself.

On a fixed Levi, the truncation projection identity reduces the pairing of two truncated
forms to a pairing with one truncation. Arthur's change from a fixed sufficiently regular
parameter to a varying one uses compactly supported kernels `Γ'_R` (Arthur 1981, §2,
Lemmas 2.1–2.2). Unfolding against the constant terms and taking their Fourier integrals
along split directions produces the sums of exponents restricted to the spaces associated
with larger parabolics. Transitivity expresses the smaller-parabolic constant term as a
further constant term of the larger one. This further averaging commutes with the
larger parabolic's split center, so the surviving restricted exponents belong to the
larger parabolic's expansion. The Fourier denominators are products of a bounded number
of root-coordinate factors. Applying the input polynomials as derivatives and taking the
regular values of the resulting entire Fourier integrals bounds the output degrees in
terms of `n` and the root data. The number of terms is bounded by the parabolic family
and the input length `b`. Over the finitely many standard Levis one can take common bounds.
The simple roots of each Levi take equal values on `t^Q` and `t`, so a common bound on
the simple roots of `G` suffices.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), pp. 309–331. Formula (11) and its use in Lemma 5(2) are on
  printed p. 321 (PDF p. 330). Relative truncation is on printed p. 312, exponent
  normalization is on p. 311, and `PE^V_{≤ l}(A)` is on pp. 315–316.
  Source `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
  `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
  [Clay Mathematics Proceedings](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=330)
- E. Lapid and J. Rogawski, *Periods of Eisenstein series: the Galois case*,
  Duke Math. J. 120 (2003), pp. 153–226, Proposition 8.4.1, as cited by Lapid for (11).
  [Publisher DOI](https://doi.org/10.1215/S0012-7094-03-12016-5)
- J. Arthur, *A trace formula for reductive groups II*, Compositio Math. 40 (1980),
  Lemma 1.3 and the orthogonal projection remark, pp. 91–92.
  Source `arthur-1980-trace-formula-reductive-groups-II`, SHA-256
  `12f250ae40730909b8cc1e9c0d679840fd0e57676f2772800f8688c125b6440f`.
  [Numdam](https://www.numdam.org/item/CM_1980__40_1_87_0/)
- J. Arthur, *The trace formula in invariant form*, Ann. of Math. 114 (1981), §2,
  pp. 13–16, especially Lemmas 2.1–2.2.
  Source `arthur-1981-trace-formula-invariant-form`, SHA-256
  `6bdf32990eb33b6d02a7bd858ace66fc85cebe2e97dca1a4be082afd958d3a43`.
  [Clay Mathematics Institute](https://www.claymath.org/library/cw/arthur/pdf/10.pdf#page=13)
