# Waldspurger's lemma VI 4: orbital integrals of `1_{ζ^{ν s} I_{α^e}}` on `E`-linear groups

`Langlands.BaseChange.SubfieldOrbitalDescent` proves
`subfieldOrbitalDescent : SubfieldOrbitalDescentStatement`, together with the lemmas it collects.

## Setting

A field `E` acts `F`-linearly on `F^n` (`[Module E (Fin n → F)]`,
`[IsScalarTower F E (Fin n → F)]`), and `subfieldUnits F E (F^n) δ` is multiplication by
`δ ∈ E^×`. The group `G' = subfieldCommutant F E n` of matrices in `GL_n(F)` commuting with every
`δ ∈ E^×`, that is, of `E`-linear automorphisms of `F^n`, comes from
`Langlands.BaseChange.SubfieldCommutantGroup`. The module defines
`rotationCosetIndicator hπ B k`, the function on `GL_{m+1}(F)` (`F` a non-archimedean local
field with uniformizer `π`) equal to `1` on the coset `ζ^k J0 F (blkOf B)` and `0` elsewhere,
with values in `ℂ`.

`compositionChain hπ B`, `J0 F (blkOf B)` (the parahoric subgroup of a block shape `B`) and
`iwahoriRotation hπ m` (the matrix `ζ`) come from `Langlands.BaseChange.CompositionParahoric`,
`repeatShape α e n hN` (written `α^e`) and `isShiftPeriodic_repeatShape` from
`RepeatedBlockShape`. Weighted orbital integrals are the Library's `weightedOrbitalIntegral ω γ hω ν f`
(`∫_{C_γ\G} ω(x) f(x⁻¹ γ x) dν(x)`, with `C_γ = twistedCentralizer (MonoidHom.id G) γ`
the centralizer, `weightedOrbitFunction` the integrand on `C_γ\G`, and `ν` a measure on the
quotient), and compatible quotient measures are `Langlands.QuotientIntegration.IsCompatible`.

In both parts, `F` is a finite extension of `ℚ_p` (`F : PadicField p`, with its canonical
topology and valuation), `n = r + 1`, `E/F` is finite with ramification index
`e = subfieldRamificationIndex F E` and residue degree `f = subfieldResidueDegree F E`, and
`D = (f, …, f)` is a block shape of `n` whose composition chain is normalized by `E^×`.

## Statement

`SubfieldOrbitalDescentStatement` (universes of `F` and `E`) is the conjunction of the
following.

1. Let `α` be a block shape of `s` with `e s = n` such that `f` divides every block size of `α`.
   Let `ϖ_E` be a uniformizer of `E`, `b` a unit of its integers, `ν ∈ ℤ` and
   `δ = b ϖ_E^ν`. Then for `γ' ∈ GL_n(F)` and `h ∈ G'`, the characteristic function of
   `ζ^{ν s} J0 F (blkOf α^e)` takes at `h⁻¹ (δ γ') h` the value
   `1_{J0 F (blkOf α^e)}(h⁻¹ γ' h)` (`rotationCosetIndicator_conj_eq_of_dvd`).
2. This part assumes the hypotheses of Waldspurger's lemma VI 3 as in
   `CyclicInductionParahoricSupportStatement`. Here `δ = b ϖ_E^ν` with `gcd(ν, e) = 1`, and
   `δ^e π^{-ν} = a` is a unit whose residue generates the residue field of `E` over that of `F`.
   Also `p ∤ e`, and `γ'` is integral with entries below the diagonal in the maximal ideal and
   diagonal entries `≡ 1`. In addition, assume the following:
   - `γ'` is `E`-linear;
   - `γ = δ γ'`, viewed as an element of `G'`, has separable characteristic polynomial;
   - all σ-algebras are Borel;
   - `μG` and `μH` are left-invariant measures on `GL_n(F)` and on `G'`. Both are finite on
     compact sets, and `μH` is positive on open sets;
   - `μS` and `μT` are right-invariant measures on the centralizers of `γ` in `GL_n(F)` and in
     `G'`. Both are finite on compact sets and positive on open sets, and they correspond
     (`μS.map val = μT.map val`);
   - `νS` and `νT` are quotient measures compatible with `(μG, μS)` and with `(μH, μT)`;
   - `ω` is a continuous character of `GL_n(F)` trivial on the centralizer of `γ` in
     `GL_n(F)`, on the centralizer of `γ` in `G'` (the statement carries both conditions) and
     on `J0 F (blkOf α^e)`;
   - the orbit integrand of the characteristic function `φ` of `ζ^{ν s} J0 F (blkOf α^e)` at
     `γ` on `GL_n(F)` is `νS`-integrable.

   Under these hypotheses (`weightedOrbitalIntegral_rotationCosetIndicator`), the `ω`-weighted
   orbital integral of `φ` at `γ` on `GL_n(F)` is

   - `0` unless `f` divides every block size of `α`;
   - `μG(J0 F (blkOf α^e)) / μH(J0 F (blkOf α^e) ∩ G')` times the `ω|_{G'}`-weighted orbital
     integral of `φ|_{G'}` at `γ` on `G'`, if `f` divides every block size of `α`.

   The element `γ` of `GL_n(F)` is written `(subfieldCommutant F E n).subtype γ` in the Lean
   statement.

The module also proves `isOpen_J0`/`isCompact_J0` (`J0 F (blkOf B)` is open and compact),
`measurable_rotationCosetIndicator` and `rotationCosetIndicator_conj` (`1_{ζ^{ν s} J0}` is
invariant under conjugation by `J0 F (blkOf B)` when `B` is shift-periodic with translation
`s ≤ m + 1`). It also proves the following:

- `rotationCosetIndicator_scalar_mul`: if `δ` shifts the chain of `B` by `ν t`, then
  `1_{ζ^{ν s} J0}(δ z) = 1_{J0}(z)`;
- `rotationCosetIndicator_conj_of_mem_subfieldCommutant`: part 1 for any `δ` shifting the chain
  of `B` by `ν t`;
- `dvd_and_mem_mul_J0_of_rotationCosetIndicator_ne_zero`: lemma VI 3 in the form used below.
  If `1_{ζ^{ν s} J0 F (blkOf α^e)}(g⁻¹ δ γ' g) ≠ 0`, then `f` divides every block size of `α`
  and `g = h u` with `h ∈ G'` and `u ∈ J0 F (blkOf α^e)`.

## Proof

Part 1. As `f` divides the blocks of `α`, `E^×` normalizes the chain of `α^e`
(`SubfieldParahoricFactorization.subfieldUnits_mem_stabilizer_repeatShape`). Then `δ = b ϖ_E^ν`
shifts it by `ν t`, with `t` the number of blocks of `α`
(`ParahoricRotationCoset.shifts_subfieldUnits_repeatShape`). Since `h` commutes with `δ`,
`h⁻¹ (δ γ') h = δ (h⁻¹ γ' h)`, and `ζ^{-ν s} δ z ∈ J0` if and only if `z ∈ J0`
(`ParahoricRotationCoset.scalar_mul_mem_coset_iff`, with `α^e` shift-periodic with translation
`s` and block shift `t`).

Part 2. If `1_{ζ^{ν s} J0}(g⁻¹ γ g) ≠ 0`, the VI 3 lemma
`CyclicInductionParahoricSupport.dvd_and_exists_linearEquiv_mul_mem_J0_of_conj_mem` applies
(its commutation hypothesis is `γ' ∈ G'`). It gives that `f` divides the blocks of `α` and
`g = g' u` with `g'` `E`-linear and `u ∈ J0`; `g'` lies in `G'` by
`SubfieldCommutantGroup.ofLinearEquiv_mem_subfieldCommutant`. If `f` does not divide every
block size, the orbit function `x ↦ ω(x) φ(x⁻¹ γ x)` therefore vanishes identically, and so
does its integral. Otherwise the measure-theoretic lemma
`Langlands.QuotientIntegration.weightedOrbitalIntegral_eq_of_compactOpen` applies with
`j : G' → GL_n(F)` the inclusion and `K = J0 F (blkOf α^e)`. Its hypotheses hold as follows:

- `j` is a closed embedding (`SubfieldCommutantGroup.isClosed_subfieldCommutant`);
- `G'` is locally compact as a closed subgroup of the locally compact `GL_n(F)`
  (`LocalFieldTopology.generalLinear_locallyCompactSpace`), and second countable;
- `K` is compact open (`isOpen_J0`, `isCompact_J0`);
- the centralizer of `γ` lies in `G'`
  (`SubfieldCommutantGroup.mem_subfieldCommutant_of_mem_twistedCentralizer`, since the
  characteristic polynomial of `γ` is separable);
- `φ` is measurable and `K`-conjugation invariant (`rotationCosetIndicator_conj`, with
  `isShiftPeriodic_repeatShape`);
- the support condition `g ∈ G' K` is the factorization above.

The lemma gives the factor `μG(K) / μH(K ∩ G')`.

## Relation to the source

Waldspurger's lemma VI 4 keeps the situation of VI 1. There `F'/F` has ramification index `e`
and residue degree `f`, `n' = n / ef`, `G' = GL(n', F')`, and `H' = GL(m', EF')`. It takes
`δ ∈ F'^×` that is `F'/F`-cuspidal, `γ' ∈ I^1_{G'}`, `α ∈ P(n/e)`, `gcd(e, p) = 1`,
`γ = δ γ'` and `d = v_{F'}(δ)`. It assumes `γ ∈ i_{EF'/F'}(H')` and `i_{F'/F}(γ)` regular
semisimple, and asserts
`I^ε_G(f^{d,e}_α, i_{F'/F}(γ)) = I^{ε'}_{G'}(f^0_{α'}, γ')` if `α = f α'`, and `0`
otherwise. Here `f^{d,e}_α` is `mes(I_{α^e})⁻¹` times the characteristic function of
`ζ^{dn/e} I_{α^e}` (IV 1).

The proof has these steps:

1. Fix `h ∈ G` with `v_F(det h) ∈ r ℤ` such that `ψ = h ψ_{F'/F}` is compatible with the
   lattice chains. Change variables to integrate `g ↦ ε(det g) f^{d,e}_α(g⁻¹ i_ψ(γ) g)` over
   `T_ψ\G`.
2. By lemma VI 3 the integrand is `0` unless `α = f α'`, and it is supported in
   `i_ψ(G') I_{α^e}`.
3. Write the integral as a sum over representatives `g ∈ G'` of `T'\G'/I_{α',G'}` (with
   `T_ψ = i_ψ(T')` by regularity), whose term at `g` is
   `mes(T_ψ\T_ψ i_ψ(g) I_{α^e,G}) · f^{d,e}_α(i_ψ(g⁻¹ γ g)) · ε(det_G(i_ψ(g)))`. Compute the
   volume as `mes(I_{α',G'})⁻¹ mes(I_{α^e,G}) mes(T'\T' g I_{α',G'})`, the test value as
   `mes(I_{α^e,G})⁻¹ mes(I_{α',G'}) f^{d,1}_{α'}(g⁻¹ γ g)`, and the weight as
   `ε'(det_{G'}(g))`, and recompose the `ε' ∘ det`-weighted orbital integral of `f^{d,1}_{α'}`
   on `G'`.
4. Use that `δ` is central in `G'`, so that `f^{d,1}_{α'}(g⁻¹ γ g) = f^0_{α'}(g⁻¹ γ' g)`.

This module proves step 2, the integral form of step 3 on the group of `E`-linear elements (part 2) and step 4 (part 1). The module's field `E` is the source's `F'` (not the unramified
extension `E` of II 1), and the `E`-action on `F^n` plays the role of `i_ψ`. That action is
compatible with the lattice chains, since `E^×` normalizes the chain of `(f, …, f)`. The
group `G'` of `E`-linear automorphisms of `F^n` is the image of the source's
`G' = GL(n', F')`, `ν = d` and `s = n/e`. The source's group `H' = GL(m', EF')` does not
appear: the module uses only that `γ` lies in `G'` and has separable characteristic
polynomial. The weighted orbital integral is unnormalized: the characteristic function `φ` of
`ζ^{ν s} I_{α^e}` replaces `f^{d,e}_α = mes(I_{α^e})⁻¹ φ`. Dividing part 2 by `μG(I_{α^e})` gives
`I^ω_G(f^{d,e}_α, γ) = μH(I_{α^e} ∩ G')⁻¹ I^{ω∘j}_{G'}(φ|_{G'}, γ)`. On `G'` part 1 says that
the integrand at `h⁻¹ γ h` is `1_{I_{α^e}}(h⁻¹ γ' h) = 1_{I_{α^e} ∩ G'}(h⁻¹ γ' h)`.

Step 3 is done by the integral identity of `WeightedOrbitalSubgroupDescent` instead of a sum
over representatives. The identification of `G'` with `GL(n', F')` as a group and the source's
identity `ε ∘ det_G ∘ i_ψ = ε' ∘ det_{G'}` with `ε' = ε ∘ N_{F'/F}` are in
`SubfieldCommutantGroup`. The module does not do the following:

- carry out step 1 (the change of variables from `i_{F'/F}` to `i_ψ`);
- transport the measures and the orbital integral on `G'` to `GL_{n'}(E)`;
- identify `I_{α^e} ∩ G'` with the parahoric subgroup `I_{α',G'}`;
- prove that the orbit integrand is integrable. The source remarks that the hypotheses make
  the orbital integrals well defined; this module assumes integrability.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), IV 1 (the functions `f^{d,e}_α`, printed p. 862),
VI 1 (the groups `G'` and the embeddings `ψ`, printed p. 883) and VI 4 (the lemma and its proof,
printed pp. 885–886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
