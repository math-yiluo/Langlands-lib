# Change of the compact subgroup in the difference statement

The setting is that of `IntertwiningConstantTermDifferenceStatement` and of the module
`Conclusion`: `G` is affine over a number field `F` and locally of finite type, `p : P → G` and
`q : Q → G` are closed immersions with `P` and `Q` affine, and `iV : V → Q` is a homomorphism with
`V` affine and `iV ≫ q` a closed immersion.

- `IsIwasawaCompact.heightPower_crossCompact_ratio_map_mul`: let `K` and `L` be subgroups of
  `G(𝔸)` with Iwasawa coverage for `Q` (`IsIwasawaCompact q K`: `K` is compact and
  `Q(𝔸) K = G(𝔸)`), with height powers `m^K_Q` and `m^L_Q`. For every parameter
  `μ` of `Q`, every `x ∈ Q(𝔸)` and every `g`,
  `m^K_Q(x g)^{-μ} m^L_Q(x g)^{μ} = m^K_Q(g)^{-μ} m^L_Q(g)^{μ}`. Of the setting, this statement
  assumes only that `G` and `Q` are affine schemes and that `q` is a closed immersion.
- `DifferenceConclusion.of_compactChange`. Hypotheses:
  - `r : ParabolicRootPresentation p l a` is a root presentation of `P` with Levi `l : M → P`, with
    `r.data.i` and `r.data.f` monomorphisms, a finite relative Weyl group, and `A`, `r.data.T` split
    tori;
  - `G` is connected reductive, `iU : U → P` and `iV` are geometric unipotent radicals, `q` is a
    parabolic subgroup, `l' : M' → Q` is a rational Levi subgroup, the multiplication `M' × V → Q`
    is an isomorphism, and `(w, c)` is a Weyl conjugation (`IsWeylConjugation p l q l' w c`);
  - `K` and `L` are maximal compact subgroups of `G(𝔸)` with the same image under the infinite
    projection, and each has Iwasawa coverage for `P` and for `Q`;
  - `rho` is a matrix representation of `G` that is a closed subgroup, and `φ` is automorphic on
    `U(𝔸)M(F) \ G(𝔸)` for the infinite part of `K` (`IsAutomorphicFunctionOn`);
  - (`hcore`) for every finite type `Ix` and every family `ψ_j`, `j ∈ Ix`, of functions that are
    automorphic on `U(𝔸)M(F) \ G(𝔸)` for the infinite part of `L`, there are a point `t`, a
    polynomial `f`, a number `k` and root functions `root m`, `m < k`, such that `t` is the image
    of a point of `Q(𝔸)`, every `root m` is differentiable in every linear coordinate system, some
    parameter `λ₀` has `f(root m λ₀) ≠ 0` for all `m`, and for some `R₀`, every `R₀`-regular `λ`
    and every `j`, `f` in left translation by `t` annihilates `M^L(w, λ)ψ_j` and
    `∏_m (X - root m λ)` annihilates `m^L_Q{}^{-wλ} C_Q E^L(ψ_j, λ) - M^L(w, λ)ψ_j`.

  Conclusion: `DifferenceConclusion r hA hT q iU iV π' w c hK hKQ φ`, the conclusion of the
  difference statement for `K` and `φ`.

The proof of `IntertwiningConstantTermDifferenceStatement` in the module `DifferenceProof` applies
this with `K` the given compact and `L` an auxiliary maximal compact subgroup that has the same
infinite projection as `K` and Iwasawa coverage for the minimal standard parabolic subgroup
(`exists_iwasawaCompact_infinite_eq`, module `GoodCompact`). J. Bernstein and E. Lapid, *On the
meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §2.1, p. 190, fix
one maximal compact subgroup `K` in good position with respect to `M_0` and record that then, for
every standard parabolic subgroup `P = MU`, `G(𝔸) = M(𝔸)U(𝔸)K` and `M(𝔸) ∩ K` is a maximal compact
subgroup of `M(𝔸)`. The formal argument does not use that property of `M(𝔸) ∩ K` and does not
establish it for `L`: it uses only the Iwasawa coverage and the equality of infinite projections
stated above.

## Convention on automorphy

In this page, "`φ` is automorphic on `U(𝔸)M(F) \ G(𝔸)` for the infinite part of `K`" abbreviates
`IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
(K.comap (ofInfinite F G).toMonoidHom) rho φ`. Here `hsmooth : SmoothOfRelativeDimension d G.X.hom`
and `hcalc : AdelicDifferentialCommutator F G hsmooth` are the data that definition takes, and they
are explicit arguments of the statements below, as is the matrix representation
`rho : MatrixRepresentation G (Fin N)`. The same abbreviation is used with `L` in place of `K`.

## Proof

The first statement follows from `IsIwasawaCompact.heightPower_map_mul`: translation by `x`
multiplies the two factors by `x^{-μ}` and `x^{μ}`, whose product is `1`.

For the second, the Library theorem `eisensteinFiniteCompactOperatorComparison` gives a finite
set `S` of real character duals, functions `φ_v`, `v ∈ S`, automorphic for the infinite part of
`L`, and a threshold `R₁` such that for every `R₁`-regular `λ`, with
`c_v(λ) = exp⟨λ, v⟩`,

- `E^K(φ, λ) = ∑_v c_v(λ) E^L(φ_v, λ)`, and
- `m^K_Q(g)^{wλ} M^K(w, λ)φ(g) = ∑_v c_v(λ) m^L_Q(g)^{wλ} M^L(w, λ)φ_v(g)`.

Apply `hcore` to the family `φ_v`, obtaining `t`, `f`, the root functions and `R₀`; these `t`,
`f` and root functions are used for `K`, so the differentiability and separation clauses are those
of `hcore`. By `exists_continuous_eisensteinSeries` (module `EisensteinContinuity`) each
`E^L(φ_v, λ)` is continuous for `λ` regular above a threshold `R₂(v)`. The regular region for `K`
is given by `R = max(max(R₀, R₁), ∑_v |R₂(v)|)`, which dominates all the thresholds
(`ParabolicRootPresentation.IsRegularParameter.mono`).

Fix an `R`-regular `λ` and put `ρ(g) = m^K_Q(g)^{-wλ} m^L_Q(g)^{wλ}`. Since `t` is the image of a
point of `Q(𝔸)`, the first statement gives `ρ(t g) = ρ(g)`. Multiplying the second comparison by
`m^K_Q(g)^{-wλ}` and using `IsIwasawaCompact.heightPower_neg_mul` gives
`M^K(w, λ)φ = ρ ∑_v c_v M^L(w, λ)φ_v`, and
`IsTranslationPolynomialSolution.mul_sum` (module `TranslationTransfer`) shows that `f` in left
translation by `t` annihilates it.

For the difference, the rational quotient of the image of `iV ≫ q` is compact because `V` is
smooth, connected and unipotent
(`AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent`), and the functions
`E^L(φ_v, λ)` are continuous and left invariant under `G(F)`
(`eisensteinSeries_leftRationalInvariant`). Hence `subgroupConstantTerm_finset_sum` (module
`EisensteinContinuity`) gives `C_Q E^K(φ, λ) = ∑_v c_v C_Q E^L(φ_v, λ)`. Together with
`m^K_Q{}^{-wλ} = ρ m^L_Q{}^{-wλ}` this gives
`m^K_Q{}^{-wλ} C_Q E^K(φ, λ) - M^K(w, λ)φ = ρ ∑_v c_v (m^L_Q{}^{-wλ} C_Q E^L(φ_v, λ) - M^L(w, λ)φ_v)`,
and `IsTranslationPolynomialSolution.mul_sum` shows that `∏_m (X - root m λ)` annihilates it.
