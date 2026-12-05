# Waldspurger's lemma VI 4 on `GL_{n'}(E)`

`Langlands.BaseChange.SubfieldOrbitalReduction` proves
`subfieldOrbitalReduction : SubfieldOrbitalReductionStatement`, together with the lemmas it
collects. It moves the descent of `Langlands.BaseChange.SubfieldOrbitalDescent` from the group of
`E`-linear elements of `GL_n(F)` to the matrix group `GL_{n'}(E)`.

## Setting

`F` is a finite extension of `ℚ_p` (`F : PadicField p`, with its canonical topology and
valuation), `n = r + 1`, and `E/F` is a finite extension with ramification index
`e = subfieldRamificationIndex F E` and residue degree `f = subfieldResidueDegree F E`. In the
summary statement `E` carries its `F`-module topology and is a non-archimedean local field, and
a ring isomorphism `φ` from the integral closure `subfieldIntegers F E` of `𝒪_F` in `E` onto
`𝒪[E]`, compatible with the inclusions into `E`, matches the two descriptions of the integers of
`E` (as in `Langlands.BaseChange.SubfieldCommutantParahoric`).

`E` acts `F`-linearly on `F^n` so that `E^×` normalizes the composition chain of the block shape
`D = (f, …, f)`. `G' = subfieldCommutant F E n` is the closed subgroup of `E`-linear elements of
`GL_n(F)` and `n' = dim_E F^n` (`Langlands.BaseChange.SubfieldCommutantGroup`). `α` is a block
shape of `s` with `e s = n`, `α^e = repeatShape α e n hN` is `α` repeated `e` times, and
`I_{α^e} = J0 F (blkOf α^e)` is its parahoric subgroup (`Langlands.BaseChange.CompositionParahoric`).
`ζ = iwahoriRotation` is the matrix with ones on the superdiagonal and `π` in the lower left
corner, and `rotationCosetIndicator hπ α^e k` is the characteristic function of `ζ^k I_{α^e}`
(`SubfieldOrbitalDescent`).

Weighted orbital integrals are the Library's `weightedOrbitalIntegral ω γ hω ν f`, the Bochner
integral `∫_{C_γ\G} ω(x) f(x⁻¹ γ x) dν(x)` over the quotient of `G` by the centralizer
`C_γ = twistedCentralizer (MonoidHom.id G) γ`, with `weightedOrbitFunction` its integrand.
Compatible triples of measures are `Langlands.QuotientIntegration.IsCompatible`.

The module defines `subfieldScalar δ`, multiplication by `δ ∈ E^×` as an element of `G'`.

## Statement

`SubfieldOrbitalReductionStatement` (universes of `F` and `E`) says the following. Suppose that
`f` divides every block size of `α`. Then there are an isomorphism of topological groups
`θ : G' ≃ₜ* GL_{n'}(E)` and a block shape `α'` of `n'` such that:

1. `α'` has as many blocks as `α`, and `f α'_i = α_i` for every block `i`;
2. an element `g ∈ G'` lies in `I_{α^e}` exactly when `θ g ∈ J0 E (blkOf α')`;
3. `det_F g = N_{E/F}(det_E(θ g))` for every `g ∈ G'`, where `N_{E/F}` is `Algebra.norm F` applied
   to units;
4. `θ` sends `subfieldScalar δ` to the scalar matrix `δ`, for every `δ ∈ E^×`;
5. the following orbital integral identity holds. Its hypotheses are those of Waldspurger's
   lemma VI 3 as in `CyclicInductionParahoricSupportStatement`: `ϖ` is a uniformizer of the
   integers of `E`, `δ = b ϖ^ν` with `b` a unit, `δ^e π^{-ν} = a` is a unit whose residue generates
   the residue field of `E` over that of `F`, `gcd(ν, e) = 1`, `p ∤ e`, and `γ'` is an integral
   matrix with entries below the diagonal in the maximal ideal and diagonal entries `≡ 1`. In
   addition:
   - `γ'` is `E`-linear;
   - `γ_E ∈ GL_{n'}(E)` satisfies `θ⁻¹ γ_E = δ γ'`, and this element of `GL_n(F)` has separable
     characteristic polynomial;
   - all σ-algebras are Borel;
   - `μG` and `μ'` are left-invariant measures on `GL_n(F)` and on `GL_{n'}(E)`, both finite on
     compact sets, with `μ'` positive on open sets;
   - `μS` and `μT'` are right-invariant measures on the centralizer of `θ⁻¹ γ_E` in `GL_n(F)` and
     on the centralizer of `γ_E` in `GL_{n'}(E)`, both finite on compact sets and positive on
     open sets, which correspond under `θ⁻¹` (the image of `μT'` under `t ↦ θ⁻¹ t` equals the
     image of `μS` under the inclusion);
   - `νS` and `νT'` are quotient measures compatible with `(μG, μS)` and with `(μ', μT')`;
   - `ω` is a continuous character of `GL_n(F)` trivial on the centralizer of `θ⁻¹ γ_E` and on
     `I_{α^e}`;
   - the orbit integrand at `θ⁻¹ γ_E` of the characteristic function `χ` of `ζ^{ν s} I_{α^e}` is
     `νS`-integrable.

   Then the `ω`-weighted orbital integral of `χ` at `θ⁻¹ γ_E` on `GL_n(F)` equals
   `μG(I_{α^e}) / μ'(J0 E (blkOf α'))` times the `(ω ∘ θ⁻¹)`-weighted orbital integral at `γ_E`
   on `GL_{n'}(E)` of the characteristic function of `θ(δ) J0 E (blkOf α')`. Here `ω ∘ θ⁻¹` is
   `ω` restricted to `G'` and composed with `θ⁻¹`, and `θ(δ)` is `θ (subfieldScalar δ)`, the
   scalar matrix `δ` by part 4.

Parts 1–3 come from part 2 of `SubfieldCommutantParahoricStatement`, part 4 is
`matrix_subfieldScalar`, and part 5 is `weightedOrbitalIntegral_rotationCosetIndicator_eq`. That
theorem holds for any isomorphism of topological groups `θ : G' ≃ₜ* GL_{n'}(E)` and block shape
`α'` satisfying part 2.

The module also proves the following:

- `subfieldScalar_commute` and `commute_map_subfieldScalar`: `subfieldScalar δ` is central in
  `G'`, and so is its image under any group isomorphism;
- `subfieldLinearMap_subfieldScalar`: as an `E`-linear map, `subfieldScalar δ` is multiplication
  by `δ`;
- `matrix_subfieldScalar`: a homomorphism `G' → GL_ι(E)` sending each `g` to its matrix in an
  `E`-basis sends `subfieldScalar δ` to the scalar matrix `δ`;
- `comp_subtype_eq_one_of_mem_centralizer` and `comp_symm_eq_one_of_mem_centralizer`: a
  character of `GL_n(F)` trivial on the centralizer of an element of `G'` is, restricted to `G'`,
  trivial on the centralizer in `G'`, and after composing with `θ⁻¹` it is trivial on the
  centralizer of `γ_E` in `GL_{n'}(E)`.

## Proof

Summary statement. Since `f` divides the blocks of `α`, `E^×` normalizes the composition chain of
`α^e` (`SubfieldParahoricFactorization.subfieldUnits_mem_stabilizer_repeatShape`). Part 2 of
`SubfieldCommutantParahoricStatement` then gives a group isomorphism `θ₀ : G' ≃* GL_{n'}(E)`, the
shape `α'` with parts 1–3, and an `E`-basis `B` of `F^n` in which `θ₀ g` is the matrix of `g`.
`SubfieldCommutantTopology.continuousMulEquivOfToLin` makes `θ₀` an isomorphism of topological
groups `θ`, and `matrix_subfieldScalar` gives part 4.

Part 5 (`weightedOrbitalIntegral_rotationCosetIndicator_eq`). Give `G'` and the quotient of `G'`
by the centralizer of `θ⁻¹ γ_E` their Borel σ-algebras.

1. Measures on `G'`. Push `μ'` forward along `θ⁻¹` to a left-invariant measure `μH` on `G'`, finite
   on compact sets and positive on open sets, because `θ⁻¹` is a homeomorphism and a group
   isomorphism. Push `μT'` forward along the restriction `c` of `θ⁻¹` to the centralizers
   (`WeightedOrbitalEquiv.centralizerEquiv`) to a right-invariant measure `μT`. Part 1 of
   `WeightedOrbitalEquivStatement` (`WeightedOrbitalEquiv.isCompatible_map`) shows that `μH`,
   `μT` and the image of `νT'` under the induced map of quotients are compatible. The
   correspondence of `μS` and `μT'` becomes the correspondence of `μS` and `μT` required by
   `SubfieldOrbitalDescent`.
2. Descent. `SubfieldOrbitalDescent.weightedOrbitalIntegral_rotationCosetIndicator` applies at
   `θ⁻¹ γ_E = δ γ'`. The triviality of `ω` on the centralizer in `G'` is
   `comp_subtype_eq_one_of_mem_centralizer`. Since `f` divides every block size of `α`, it gives
   that the `ω`-weighted orbital integral of `χ` on `GL_n(F)` is `μG(I_{α^e}) / μH(I_{α^e} ∩ G')`
   times the `ω|_{G'}`-weighted orbital integral of `χ|_{G'}` on `G'`.
3. Change of variables. Part 2 of `WeightedOrbitalEquivStatement`
   (`WeightedOrbitalEquiv.integrable_and_weightedOrbitalIntegral_map`) along `θ⁻¹` turns the
   orbital integral on `G'` into the `(ω|_{G'} ∘ θ⁻¹)`-weighted orbital integral at `γ_E` of
   `χ ∘ θ⁻¹` on `GL_{n'}(E)`, with respect to `νT'`.
4. Volume. The preimage of `I_{α^e} ∩ G'` under `θ⁻¹` is `J0 E (blkOf α')` by part 2, so
   `μH(I_{α^e} ∩ G') = μ'(J0 E (blkOf α'))`.
5. Integrand. For `x ∈ GL_{n'}(E)`, `θ⁻¹(x⁻¹ γ_E x) = h⁻¹ (δ γ') h` with `h = θ⁻¹ x ∈ G'`. By
   `SubfieldOrbitalDescent.rotationCosetIndicator_conj_eq_of_dvd`, `χ` takes there the value
   `1_{I_{α^e}}(h⁻¹ γ' h)`, which is `1_{J0 E (blkOf α')}(x⁻¹ θ(γ') x)` by part 2. Since
   `γ_E = θ(δ) θ(γ')` and `θ(δ)` is central (`commute_map_subfieldScalar`), this equals
   `1_{J0 E (blkOf α')}(θ(δ)⁻¹ x⁻¹ γ_E x)`, the characteristic function of
   `θ(δ) J0 E (blkOf α')` at `x⁻¹ γ_E x`.

## Relation to the source

In Waldspurger's paper, lemma VI 4 (printed pp. 885–886) keeps the situation of VI 1: `F'/F` has
ramification index `e` and residue degree `f`, `n' = n / ef` and `G' = GL(n', F')`. The lemma
takes `δ ∈ F'^×` that is `F'/F`-cuspidal (VI 2), `γ' ∈ I^1_{G'}`, `α ∈ P(n/e)` and
`gcd(e, p) = 1`, and puts `γ = δ γ'` and `d = v_{F'}(δ)`. It assumes that `γ` lies in the image of
`H' = GL(m', EF')` and that `i_{F'/F}(γ)` is regular semisimple, and asserts
`I^ε_G(f^{d,e}_α, i_{F'/F}(γ)) = I^{ε'}_{G'}(f^0_{α'}, γ')` if `α = f α'` with `α' ∈ P(n')`,
and `0` otherwise. Here `ε' = ε ∘ N_{F'/F}`, and `f^{d,e}_α` is `mes(I_{α^e})⁻¹` times the
characteristic function of `ζ^{dn/e} I_{α^e}` (IV 1, printed p. 862).

The module's `E` is the source's `F'` (not the unramified extension `E` of II 1), and
`GL_{n'}(E)` is the source's `G'`. The group of `E`-linear elements of `GL_n(F)` is the image of
`i_ψ`, and `θ⁻¹` plays the role of `i_ψ`. The coordinates of `θ` come from a basis adapted to the
chain of `α^e`, as `ψ` is compatible with the lattice chains. The parameters match by `ν = d` and
`s = n/e`, so that `χ = μG(I_{α^e}) f^{d,e}_α` when `f^{d,e}_α` is normalized with `μG`. Parts 1
and 2 correspond to the conclusion `α = f α'` and to the equality `L^β_{i,G} = L^{α'}_{i,G'}` at
the end of the proof of VI 3 (printed pp. 884–885), from which
`I_{α^e,G} ∩ i_ψ(G') = i_ψ(I_{α',G'})`. VI 4 uses this equality in the volume of the quotient
double cosets, which involves the ratio `mes(I_{α^e,G}) / mes(I_{α',G'})`, and in the reciprocal
factor relating `f^{d,e}_α ∘ i_ψ` to `f^{d,1}_{α'}`. For `ω = ε ∘ det_G`, part 3 gives
`ω ∘ θ⁻¹ = ε ∘ N_{E/F} ∘ det_E = ε' ∘ det_{G'}`, the identity
`ε ∘ det_G ∘ i_ψ = ε' ∘ det_{G'}` of p. 886. An unramified `ε` is trivial on `I_{α^e}`, whose
elements have unit determinants.

The source's proof writes the orbital integral, after VI 3, as a sum over `T'\G'/I_{α',G'}` of
the ambient double-coset volume times the test value times `ε(det_G(i_ψ(g)))`. It then compares
the three factors with those on `G'` and recomposes the integral
`∫_{T'\G'} ε' ∘ det(g) f^{d,1}_{α'}(g⁻¹ γ g) dg`. Part 5 is the integral form of this step.
Dividing part 5 by `μG(I_{α^e})` gives `I^ω_G(f^{d,e}_α, θ⁻¹ γ_E)` as `μ'(J0 E (blkOf α'))⁻¹`
times the `(ω ∘ θ⁻¹)`-weighted orbital integral of the characteristic function of
`δ J0 E (blkOf α')` at `γ_E`. Since `b` is a unit, `δ J0 E (blkOf α') = ϖ^d J0 E (blkOf α')`, so
this function is `μ'(J0 E (blkOf α')) f^{d,1}_{α'}` when `f^{d,1}_{α'}` is normalized with `μ'`.
For `ω = ε ∘ det_G` the right side is then the source's recomposed integral at `γ_E`. The
source then uses that `δ` is central in `G'` to replace `f^{d,1}_{α'}(g⁻¹ γ g)` by
`f^0_{α'}(g⁻¹ γ' g)`. In the proof above this is step 5, but the statement keeps the
characteristic function of `δ J0 E (blkOf α')` at `γ_E`.

The module does not do the following:

- carry out step 1 of the source's proof, the change of variables from `i_{F'/F}` to `i_ψ`;
- treat the branch where `α` is not of the form `f α'` (part 2 of
  `SubfieldOrbitalDescentStatement` shows that the orbital integral vanishes there);
- use the group `H'`: it assumes only that `θ⁻¹ γ_E` has separable characteristic polynomial;
- prove that the orbit integrand is integrable (the source remarks that the hypotheses make the
  orbital integrals well defined);
- fix Haar measures: `μG`, `μ'`, `μS`, `μT'` are arbitrary measures with the stated invariance
  and finiteness properties, and the volumes appear explicitly;
- state the rewriting of `δ J0 E (blkOf α')` as `ϖ^d J0 E (blkOf α')` or the final form with
  `f^0_{α'}` at `γ'`.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), IV 1 (the functions `f^{d,e}_α`, printed p. 862), VI 1
(the groups `G'` and the embeddings `i_ψ`, printed p. 883), VI 3 (the end of the proof of the
lemma, printed pp. 884–885) and VI 4 (the lemma and its proof, printed pp. 885–886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
