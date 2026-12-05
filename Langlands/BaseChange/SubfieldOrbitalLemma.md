# Waldspurger's lemma VI 4 with the normalized parahoric functions

`Langlands.BaseChange.SubfieldOrbitalLemma` proves
`subfieldOrbitalLemma : SubfieldOrbitalLemmaStatement`, together with the lemmas it collects. It
puts Waldspurger's lemma VI 4 in the form of the source: both branches, with the functions
`f^{d,e}_α` and `f^0_{α'}` normalized by the volumes of their parahoric subgroups, and with the
orbital integral on `GL_{n'}(E)` taken at the image of `γ'` rather than at the image of `γ = δ γ'`.
It is built on `Langlands.BaseChange.SubfieldOrbitalReduction` and
`Langlands.BaseChange.SubfieldOrbitalDescent`.

## Setting

The setting is that of `Langlands.BaseChange.SubfieldOrbitalReduction`. `F` is a finite extension
of `ℚ_p` (`F : PadicField p`, with its canonical topology and valuation) with uniformizer `π`,
`n = r + 1`, and `E/F` is a finite extension with ramification index
`e = subfieldRamificationIndex F E` and residue degree `f = subfieldResidueDegree F E`. In the
summary statement `E` carries its `F`-module topology and is a non-archimedean local field, and a
ring isomorphism `φ` from the integral closure `subfieldIntegers F E` of `𝒪_F` in `E` onto
`𝒪[E]`, compatible with the inclusions into `E`, matches the two descriptions of the integers of
`E`.

`E` acts `F`-linearly on `F^n` so that `E^×` normalizes the composition chain of the block shape
`D = (f, …, f)`. `G' = subfieldCommutant F E n` is the closed subgroup of `E`-linear elements of
`GL_n(F)`, `n' = dim_E F^n`, and `subfieldScalar δ ∈ G'` is multiplication by `δ ∈ E^×`. `α` is a
block shape of `s` with `e s = n`, `α^e = repeatShape α e n hN` is `α` repeated `e` times, and
`I_{α^e} = J0 F (blkOf α^e)` is its parahoric subgroup. `ζ = iwahoriRotation` is the matrix with
ones on the superdiagonal and `π` in the lower left corner, and
`rotationCosetIndicator hπ α^e k` is the characteristic function of `ζ^k I_{α^e}`.

Weighted orbital integrals are the Library's `weightedOrbitalIntegral ω γ hω ν f`, the Bochner
integral `∫_{C_γ\G} ω(x) f(x⁻¹ γ x) dν(x)` over the quotient of `G` by the centralizer
`C_γ = twistedCentralizer (MonoidHom.id G) γ`, with `weightedOrbitFunction` its integrand.
Compatible triples of measures are `Langlands.QuotientIntegration.IsCompatible`.

The hypotheses of Waldspurger's lemma VI 3 are those of `CyclicInductionParahoricSupportStatement`:
`ϖ` is a uniformizer of the integers of `E`, `δ = b ϖ^ν` with `b` a unit, `δ^e π^{-ν} = a` is a
unit whose residue generates the residue field of `E` over that of `F`, `gcd(ν, e) = 1`, `p ∤ e`,
and `γ'` is an integral matrix with entries below the diagonal in the maximal ideal and diagonal
entries `≡ 1`. Below, `γ'` is moreover `E`-linear, and `γ = δ γ'` is the element of `GL_n(F)` whose
linear map is `δ` times that of `γ'`.

## Statement

`SubfieldOrbitalLemmaStatement` (universes of `F` and `E`) says the following, in the setting and
under the hypotheses of VI 3 above.

1. Vanishing. Suppose that `f` does not divide every block size of `α`. Then for every character
   `ω` of `GL_n(F)` trivial on the centralizer of `γ`, every measure `νS` on the quotient of
   `GL_n(F)` by that centralizer (for any σ-algebra) and every constant `c ∈ ℂ`, the `ω`-weighted
   orbital integral at `γ` of `c` times the characteristic function of `ζ^{ν s} I_{α^e}` is `0`.
2. Normalized identity. Suppose that `f` divides every block size of `α`. Then there are an
   isomorphism of topological groups `θ : G' ≃ₜ* GL_{n'}(E)` and a block shape `α'` of `n'` such
   that:
   - `α'` has as many blocks as `α`, and `f α'_i = α_i` for every block `i`;
   - an element `g ∈ G'` lies in `I_{α^e}` exactly when `θ g ∈ J0 E (blkOf α')`;
   - `det_F g = N_{E/F}(det_E(θ g))` for every `g ∈ G'`;
   - `θ` sends `subfieldScalar δ` to the scalar matrix `δ`, for every `δ ∈ E^×`;
   - the following identity holds under the hypotheses of VI 3, for every `γ'_E ∈ GL_{n'}(E)`
     with `θ⁻¹ γ'_E = γ'`, if in addition:
     - `γ` has separable characteristic polynomial;
     - all σ-algebras on the groups are Borel;
     - `μG` and `μ'` are left-invariant measures on `GL_n(F)` and on `GL_{n'}(E)`, both finite on
       compact sets and positive on open sets;
     - `μS` and `μT'` are right-invariant measures on the centralizer of `γ` in `GL_n(F)` and on
       the centralizer of `γ'_E` in `GL_{n'}(E)`, both finite on compact sets and positive on
       open sets, which correspond under `θ⁻¹` (the image of `μT'` under `t ↦ θ⁻¹ t` equals the
       image of `μS` under the inclusion);
     - `νS` and `νT'` are quotient measures compatible with `(μG, μS)` and with `(μ', μT')`;
     - `ω` is a continuous character of `GL_n(F)` trivial on the centralizer of `γ` and on
       `I_{α^e}`;
     - the orbit integrand at `γ` of `f^{ν,e}_α = μG(I_{α^e})⁻¹ 1_{ζ^{ν s} I_{α^e}}` is
       `νS`-integrable.

     Then the `ω`-weighted orbital integral of `f^{ν,e}_α` at `γ` on `GL_n(F)` equals the
     `(ω ∘ θ⁻¹)`-weighted orbital integral of `f^0_{α'} = μ'(J0 E (blkOf α'))⁻¹ 1_{J0 E (blkOf α')}`
     at `γ'_E` on `GL_{n'}(E)`. Here `ω ∘ θ⁻¹` is `ω` restricted to `G'` and composed with `θ⁻¹`;
     it is trivial on the centralizer of `γ'_E` by `comp_symm_eq_one_of_central`.

Part 1 is `weightedOrbitalIntegral_eq_zero_of_not_dvd`. The identity in part 2 is
`weightedOrbitalIntegral_normalized_eq`, which holds for any isomorphism of topological groups
`θ : G' ≃ₜ* GL_{n'}(E)` and block shape `α'` such that `g ∈ I_{α^e}` exactly when
`θ g ∈ J0 E (blkOf α')`.

The module also proves the following:

- `weightedOrbitFunction_const_mul` and `weightedOrbitalIntegral_const_mul`: the weighted orbit
  function and the weighted orbital integral of `c φ` are `c` times those of `φ`;
- `weightedOrbitalIntegral_central_mul`: for `t` central, the weighted orbital integral at `t δ`,
  for the quotient measure carried over along the equality of centralizers
  (`leftQuotientEquivOfEq`), equals the weighted orbital integral at `δ` of `x ↦ φ(t x)`;
- `map_subfieldScalar_mem_center`: the image of `subfieldScalar δ` under an isomorphism of
  topological groups is central;
- `subtype_symm_central_mul`: `θ⁻¹(θ(δ) y) = δ θ⁻¹(y)` in `GL_n(F)`;
- `comp_symm_eq_one_of_central`: if `θ⁻¹ y = γ'` and `γ = δ γ'`, a character of `GL_n(F)` trivial
  on the centralizer of `γ`, restricted to `G'` and composed with `θ⁻¹`, is trivial on the
  centralizer of `y`.

## Proof

Part 1 (`weightedOrbitalIntegral_eq_zero_of_not_dvd`). By
`SubfieldOrbitalDescent.dvd_and_mem_mul_J0_of_rotationCosetIndicator_ne_zero` (the support part of
VI 3), if the characteristic function of `ζ^{ν s} I_{α^e}` is nonzero at some conjugate
`x⁻¹ γ x`, then `f` divides every block size of `α`. Under the hypothesis of part 1 the integrand
vanishes at every point of the quotient, so the integral is `0`
(`Langlands.TraceFormula.weightedOrbitalIntegral_eq_zero_of_forall`).

Part 2. `SubfieldOrbitalReductionStatement` gives `θ`, `α'` and the four listed properties. The
identity (`weightedOrbitalIntegral_normalized_eq`) is proved as follows.

1. Translation. Put `t = θ(subfieldScalar δ)`, central in `GL_{n'}(E)`
   (`map_subfieldScalar_mem_center`), and `γ_E = t γ'_E`. By `subtype_symm_central_mul`,
   `θ⁻¹ γ_E = δ θ⁻¹ γ'_E = δ γ' = γ`. The centralizers of `γ_E` and `γ'_E` are equal
   (`twistedCentralizer_central_mul`); carry `μT'` and `νT'` over to them along this equality
   (`subgroupContinuousMulEquivOfEq`, `leftQuotientEquivOfEq`). The carried measures keep the
   invariance, finiteness and positivity properties, are compatible with `μ'`
   (`isCompatible_map_equiv` along the identity of `GL_{n'}(E)`), and still correspond to `μS`
   under `θ⁻¹`.
2. Volume. `I_{α^e}` is open, compact and contains `1` (`SubfieldOrbitalDescent.isOpen_J0`,
   `SubfieldOrbitalDescent.isCompact_J0`), so `μG(I_{α^e})` is a positive real number.
   Therefore the integrability of the orbit integrand of `f^{ν,e}_α` gives that of the
   characteristic function of `ζ^{ν s} I_{α^e}` (`weightedOrbitFunction_const_mul`).
3. Reduction. Pull the constant out (`weightedOrbitalIntegral_const_mul`) and apply
   `SubfieldOrbitalReduction.weightedOrbitalIntegral_rotationCosetIndicator_eq` at `γ_E`. The
   orbital integral of the characteristic function at `γ` is `μG(I_{α^e}) / μ'(J0 E (blkOf α'))`
   times the `(ω ∘ θ⁻¹)`-weighted orbital integral at `γ_E` of the characteristic function of
   `t J0 E (blkOf α')`.
4. Centrality. By `weightedOrbitalIntegral_central_mul`, this integral at `γ_E = t γ'_E` equals the
   integral at `γ'_E` of `x ↦ 1_{t J0 E (blkOf α')}(t x) = 1_{J0 E (blkOf α')}(x)`, for `νT'`.
5. Constants. The factor `μG(I_{α^e})⁻¹` cancels `μG(I_{α^e})`, leaving
   `μ'(J0 E (blkOf α'))⁻¹` times the orbital integral of `1_{J0 E (blkOf α')}`, which is the
   orbital integral of `f^0_{α'}` (`weightedOrbitalIntegral_const_mul`). The cancellation uses only
   `μG(I_{α^e}) ≠ 0`.

## Relation to the source

In Waldspurger's paper, lemma VI 4 (printed pp. 885–886) keeps the situation of VI 1 (printed
p. 883): `F'/F` has ramification index `e` and residue degree `f`, `n' = n / ef` and
`G' = GL(n', F')`. The lemma takes `δ ∈ F'^×` that is `F'/F`-cuspidal, `γ' ∈ I^1_{G'}`,
`α ∈ P(n/e)` and `gcd(e, p) = 1`, and puts `γ = δ γ'` and `d = v_{F'}(δ)`. It assumes that `γ`
lies in the image of `H' = GL(m', EF')` and that `i_{F'/F}(γ)` is regular semisimple, and asserts

`I^ε_G(f^{d,e}_α, i_{F'/F}(γ)) = I^{ε'}_{G'}(f^0_{α'}, γ')` if `α = f α'` with `α' ∈ P(n')`,
and `0` otherwise.

Here `ε' = ε ∘ N_{F'/F}`. By IV 1 (printed p. 862), `f^{d,e}_α` is the characteristic function of
`ζ^{nd/e} I_{α^e}` divided by `mes(I_{α^e})`, and `f^0_{α'}` is the characteristic function of
`I_{α'}` divided by `mes(I_{α'})`.

The module's `E` is the source's `F'` (not the unramified extension `E` of II 1), and
`GL_{n'}(E)` is the source's `G'`. The group of `E`-linear elements of `GL_n(F)` is the image of
the embedding `i_ψ` of the proof, and `θ⁻¹` plays the role of `i_ψ`; its coordinates come from a
basis adapted to the chain of `α^e`, as `ψ` is compatible with the lattice chains. The parameters
match by `ν = d` and `s = n/e`, so that `ζ^{ν s} = ζ^{nd/e}` and `f^{ν,e}_α` is the source's
`f^{d,e}_α` with `mes` given by `μG`; likewise `f^0_{α'}` is the source's function with `mes`
given by `μ'`. The element `γ'_E` is the source's `γ' ∈ G'`, and the module's `γ ∈ GL_n(F)` is its
`i_ψ(γ)`. For `ω = ε ∘ det_G`, the determinant property gives
`ω ∘ θ⁻¹ = ε ∘ N_{E/F} ∘ det_E = ε' ∘ det_{G'}`, so the right side is the source's
`I^{ε'}_{G'}(f^0_{α'}, γ')`. An unramified `ε` is trivial on `I_{α^e}`, whose elements have unit
determinants. Part 1 is the second case of the lemma, part 2 the first.

The source's proof first moves from `i_{F'/F}(γ)` to `i_ψ(γ) = h i_{F'/F}(γ) h⁻¹` by a change of
variables, with `v_F(det h) ∈ rℤ`. It then applies VI 3, compares the volumes, the test values and
the weights on the double cosets `T'\G'/I_{α',G'}`, and recomposes the integral
`∫_{T'\G'} ε' ∘ det(g) f^{d,1}_{α'}(g⁻¹ γ g) dg`. These steps are carried out in
`SubfieldOrbitalReduction` and the modules it uses. The source ends: "Il reste à remarquer que `δ`
est central dans `G'`", which turns `f^{d,1}_{α'}(g⁻¹ γ g)` into `f^0_{α'}(g⁻¹ γ' g)`. Step 4 of
the proof above is this remark, and step 5 removes the volume normalizations.

The module does not do the following:

- carry out the first step of the source's proof, the change of variables from `i_{F'/F}` to
  `i_ψ`: the action of `E` on `F^n` is fixed, and `γ` is defined through it;
- use the group `H'`: it assumes only that `γ` has separable characteristic polynomial;
- impose the hypothesis `γ' ∈ I^1_{G'}` on `G'`: as in `CyclicInductionParahoricSupportStatement`,
  the conditions on `γ'` are imposed on its matrix in `GL_n(F)`;
- prove that the orbit integrand is integrable (the source remarks that the hypotheses make the
  orbital integrals well defined);
- fix Haar measures: `μG`, `μ'`, `μS`, `μT'` are arbitrary measures with the stated invariance,
  finiteness and positivity properties.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), IV 1 (the functions `f^{d,e}_α` and `f^0_α`, printed
p. 862), VI 1 (the groups `G'` and the embeddings `i_ψ`, printed p. 883), VI 3 (the support of the
functions, printed pp. 884–885) and VI 4 (the lemma and its proof, printed pp. 885–886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
