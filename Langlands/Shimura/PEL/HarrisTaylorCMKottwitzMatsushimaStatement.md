# Matsushima's formula on the Harris CM tower and the vanishing outside the middle degree

For a coefficient system of regular highest weight, the `λ`-adic cohomology of the
Library's CM Shimura varieties of Harris's signature vanishes outside the middle degree
`n - 1`. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), printed p. 658, proves the vanishing outside the
degree `dim S_K` from Matsushima's formula (printed p. 655, citing Borel–Wallach VII.5.2)
and the theorem of Vogan and Zuckerman (Compositio Math. 53 (1984), Theorems 5.5 and 5.6),
for his groups of unitary similitudes, whose similitude kernel is over `ℝ` a product of
unitary groups `U(n(i), n(i'))` with `n(i) + n(i') = n` (printed pp. 654–655). Harris's
signature is the specialization with a single noncompact factor, of signature `(n - 1, 1)`,
for which `dim S_K = n - 1`. This module

- states the comparison input, Matsushima's formula together with the comparison of the
  `λ`-adic cohomology with the cohomology of the complex points and the reduction from
  the similitude group to `SU(n - 1, 1)`, as `CMHarrisLambdaCohomologyMatsushimaStatement`
  (not proved here);
- proves that this input and the statement
  `Langlands.Archimedean.SpecialUnitaryRegularVanishingStatement` of Vogan and Zuckerman
  for regular coefficients (module
  `Langlands/Representation/Archimedean/SpecialUnitaryRegularCohomologyStatement`) give
  the vanishing of `H^i(S_U ×_F F̄, W)_λ` for `i ≠ n - 1`;
- proves that this vanishing gives the published
  `CMHarrisKottwitzRegularVanishingStatement` (module
  `Langlands/Shimura/PEL/HarrisTaylorCMKottwitzRegularStatement`) on the Hecke
  multiplicity spaces.

All declarations are in namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel` and use
the variables of `HarrisTaylorCMKottwitzRegularStatement`: the division algebra data `D`,
Harris's charts `C` (signature `(n - 1, 1)` at the distinguished real place and `(n, 0)`
at the others), the geometric inputs of the tower, the coefficient field `K`, the
algebraic representation `ρ` of the similitude group on `W`, and the level `U`. The local
notation `levelCohomology(i)` is `cmHarrisLambdaCohomology … U ρ ℓ … (hRigid U) lam i`,
the `λ`-adic cohomology `H^i(S_U ×_F F̄, W)_λ` of the level `U`, an action of
`Gal(F̄/F)` on a `K_λ`-module.

## Statements

- `CMHarrisLambdaCohomologyMatsushimaStatement`: assume the hypotheses of the published
  `CMHarrisKottwitzRegularVanishingStatement` that do not involve `π_f`: every nonzero
  element of `A` is a unit (`A` is a division algebra, so `S_U` is proper); `3 ≤ n` or
  there is a real place other than the distinguished one; `ρ` is irreducible over `K̄`;
  and `ρ` has regular highest weight
  (`Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight n ρ`). Then for every
  prime `ℓ`, every place `λ` of `K` above `ℓ` and every degree `i`, if
  `H^i(S_U ×_F F̄, W)_λ` is nonzero, there are a complex vector space `X` with an
  irreducible, admissible, unitarizable `(𝔰𝔩_n(ℂ), S(U(n - 1) × U(1)))`-module structure
  `(ρ_K, π)` (`IsSpecialUnitaryGKModule n (n - 1)`, `IsIrreducibleGKModule`,
  `IsAdmissibleGKModule`, `IsSpecialUnitaryUnitarizable n (n - 1)`) and an irreducible
  finite-dimensional representation `σ` of `𝔰𝔩_n(ℂ)` with
  `HasRegularHighestWeight n σ`, such that the relative Lie algebra cohomology
  `H^i(𝔰𝔩_n(ℂ), 𝔨; X ⊗ F)`, for `𝔨` the complexified Lie algebra of
  `S(U(n - 1) × U(1))` (`relativeLieAlgebraCohomology (lieTensorRepresentation π σ)
  (specialUnitaryCompactLie n (n - 1)) i`), is nonzero.

  Origin: choose a field isomorphism `\bar K_λ ≅ ℂ`. The comparison theorem gives
  `H^i(S_U ×_F F̄, W)_λ ⊗ \bar K_λ ≅ H^i(S_U(ℂ), W_ℂ)`.

  *The real group.* `G(ℝ)` consists of the families `(g_τ)` of unitary similitudes of the
  hermitian spaces `V_τ` at the real places `τ` with a common similitude factor; `V_τ`
  has signature `(n - 1, 1)` at the distinguished place and `(n, 0)` at the others. Its
  derived group is the product of the groups `SU(V_τ)`. The group `K_∞` contains the
  centre `Z(ℝ)` and the compact factors `SU(n)` (Kottwitz, printed p. 659: `K_∞/Z(ℝ)` is
  connected). For the complexified Lie algebras `𝔤` of `G(ℝ)`, `𝔨_∞` of `K_∞` and
  `𝔰𝔩_n(ℂ)` of `SU(n - 1, 1)`, this gives `𝔤 = 𝔨_∞ + 𝔰𝔩_n(ℂ)` with
  `𝔨_∞ ∩ 𝔰𝔩_n(ℂ) = 𝔨`, and `𝔤/𝔨_∞ = 𝔰𝔩_n(ℂ)/𝔨` is the noncompact
  part `𝔭` of `𝔰𝔲(n - 1, 1)`. The centre `Z(ℝ)` acts trivially on `𝔭`.

  *Matsushima's formula with central characters.* Since `S_U` is compact, Matsushima's
  formula (Borel–Wallach VII.5.2, in the form of Kottwitz, printed p. 655) writes
  `H^i(S_U(ℂ), W_ℂ)` as a finite sum of terms `m(π) · π_f^U ⊗ H^i(𝔤, K_∞; π_∞ ⊗ W_ℂ)`
  over the automorphic representations `π = π_f ⊗ π_∞` of `G(𝔸)`, where `m(π)` is the
  multiplicity of `π` in the space of automorphic forms on `G(ℚ)\G(𝔸)` that transform
  under the centre `Z(𝔸)` by the central character `χ_π` of `π` itself. These central
  characters vary with `π`: the coefficients constrain only their restrictions to `Z(ℝ)`,
  and the finite parts differ in general (multiplying the automorphic forms by a
  finite-order idele class character of the similitude factor with trivial archimedean
  component keeps `π_∞` and changes `χ_π`). As `Z(ℝ) ⊂ K_∞` acts trivially on `Λ^i 𝔭`, a
  nonzero `K_∞`-equivariant cochain `Λ^i 𝔭 → π_∞ ⊗ W_ℂ` forces the restriction of `χ_π`
  to `Z(ℝ)` to be the inverse of the central character of `W_ℂ` (compare Kottwitz,
  printed pp. 657 and 659). This restriction need not be unitary: on the positive real
  scalars `W_ℂ` acts by some `r ↦ r^m`, and twisting `W` by a power of the similitude
  factor changes `m` without changing the regularity of the weight. So `π_∞` is in
  general only essentially unitary (Kottwitz, printed p. 658): `|χ_π|` is determined by
  its values on the positive real scalars, so multiplying the automorphic forms of the
  `χ_π`-space by a real power of the absolute value of the similitude factor, a character
  of `G(ℚ)\G(𝔸)`, makes their central character unitary, and `π_∞` is the twist of an
  irreducible unitary representation of `G(ℝ)` by a character that is trivial on the
  derived group. Hence the
  restriction of `π_∞` to `SU(n - 1, 1)` is unitary, and it is a finite sum of
  irreducible unitary representations (`G(ℝ)` is a finite extension of `Z(ℝ)` times the
  derived group, `Z(ℝ)` acts by scalars and the compact factors `SU(n)` act through
  finite-dimensional representations), whose Harish-Chandra modules `X_j` are irreducible
  admissible unitarizable `(𝔰𝔩_n(ℂ), S(U(n - 1) × U(1)))`-modules. As an
  `𝔰𝔩_n(ℂ)`-module, `W_ℂ` is a sum of copies of its factor `F` at the distinguished
  place, which is irreducible of regular highest weight (`IsRegularHighestWeight` asks for
  regularity at every factor).

  *Restriction to `SU(n - 1, 1)`.* Suppose `H^i(𝔤, K_∞; π_∞ ⊗ W_ℂ)` is nonzero. The
  Casimir operator of `𝔰𝔩_n(ℂ)`, which is central in the enveloping algebra of `𝔤`,
  acts by the same scalar on `π_∞`, hence on every `X_j`, and on `F` (Wigner's lemma, as
  in Vogan–Zuckerman, Proposition 5.4(b), citing Borel–Wallach). Restricting cochains from
  `𝔤` to `𝔰𝔩_n(ℂ)` maps the `K_∞`-equivariant cochains `Hom_{K_∞}(Λ^i 𝔭, π_∞ ⊗ W_ℂ)`
  injectively into the `𝔨`-equivariant cochains `Hom_𝔨(Λ^i 𝔭, π_∞ ⊗ W_ℂ)` of the
  restricted coefficients, since both are determined by their values on the common
  noncompact tangent space `𝔭`; and it commutes with the relative differentials, both
  being restrictions of the Chevalley–Eilenberg differential, and the bracket of
  `𝔰𝔩_n(ℂ)` being that of `𝔤`. The target complex is a finite sum of copies of the
  complexes `Hom_𝔨(Λ^• 𝔭, X_j ⊗ F)` of the unitary constituents. These complexes are
  finite-dimensional (the `X_j` are admissible) and, by Proposition 5.4(c), have
  cohomology equal to their cochains, so their differentials vanish. By the injectivity
  and compatibility of the restriction, the differentials of the `(𝔤, K_∞)`-complex
  vanish too, so `H^i(𝔤, K_∞; π_∞ ⊗ W_ℂ) = Hom_{K_∞}(Λ^i 𝔭, π_∞ ⊗ W_ℂ)`, and the
  restriction embeds it in a sum of copies of the spaces
  `Hom_𝔨(Λ^i 𝔭, X_j ⊗ F) = H^i(𝔰𝔩_n(ℂ), 𝔨; X_j ⊗ F)`. One of these is therefore nonzero.
  As `S(U(n - 1) × U(1))` is connected, this relative cohomology is the
  `(𝔰𝔩_n(ℂ), S(U(n - 1) × U(1)))`-cohomology of Vogan and Zuckerman.
- `CMHarrisLambdaCohomologyRegularVanishingStatement`: under the same hypotheses,
  `H^i(S_U ×_F F̄, W)_λ = 0` (`Subsingleton`) for every `ℓ`, `λ` and every degree
  `i ≠ n - 1` (Kottwitz, printed p. 658, in the case of Harris's signature, where
  `dim S_K = n - 1`).

## Theorems

- `pred_mul_sub_pred n : (n - 1) * (n - (n - 1)) = n - 1`: the degree `p q` of Vogan and
  Zuckerman for `SU(n - 1, 1)` is `n - 1` (natural-number subtraction; both sides are `0`
  for `n = 0`).
- `cmHarrisLambdaCohomologyRegularVanishing_of_matsushima`:
  `SpecialUnitaryRegularVanishingStatement` and
  `CMHarrisLambdaCohomologyMatsushimaStatement` imply
  `CMHarrisLambdaCohomologyRegularVanishingStatement`. Proof: if
  `H^i(S_U ×_F F̄, W)_λ` were nonzero for some `i ≠ n - 1`, the Matsushima statement
  gives `X` and `σ` with nonzero `H^i(𝔰𝔩_n(ℂ), 𝔨; X ⊗ F)`, while the Vogan–Zuckerman statement
  with `p = n - 1` makes it zero, since `i ≠ (n - 1)(n - (n - 1))` by
  `pred_mul_sub_pred`.
- `cmHarrisKottwitzRegularVanishing_of_lambdaCohomologyVanishing`:
  `CMHarrisLambdaCohomologyRegularVanishingStatement` implies the published
  `CMHarrisKottwitzRegularVanishingStatement`. Proof: given `π_f`, `ℓ`, `λ`, a degree
  `i ≠ n - 1` and the fixed-vector comparison in degree `i`, the published isomorphism
  `cmHarrisLambdaTowerExtendScalarsFixedVectorsIso` (module
  `Langlands/Shimura/PEL/HarrisTaylorCMLambdaTower`), taken with `M = K_λ`, identifies the
  vectors of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the level of `U` with
  `K_λ ⊗_{K_λ} H^i(S_U ×_F F̄, W)_λ`, which is zero because `H^i(S_U ×_F F̄, W)_λ` is. The
  Hecke multiplicity space in degree `i` is a space of `H(U)`-linear maps into these
  fixed vectors, so it is zero.
- `cmHarrisKottwitzRegularVanishing_of_matsushima`: the composite of the two theorems:
  `SpecialUnitaryRegularVanishingStatement` and
  `CMHarrisLambdaCohomologyMatsushimaStatement` imply
  `CMHarrisKottwitzRegularVanishingStatement`.

With the published reduction `cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity`,
proofs of `SpecialUnitaryRegularVanishingStatement`,
`CMHarrisLambdaCohomologyMatsushimaStatement` and `CMHarrisKottwitzTraceIdentityStatement`
give `CMHarrisKottwitzRegularMiddleDegreeStatement`. The trace identity and the
middle-degree statement named here take the ordinary Kottwitz polynomial
`IsKottwitzPolynomial` at the chart places; the forms to use are their right-frame
forms, with Kottwitz's polynomial `IsKottwitzFramePolynomial` for the action of the
tower, and
`RightFrame.cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity` gives
`RightFrame.CMHarrisKottwitzRegularMiddleDegreeStatement` from
`RightFrame.CMHarrisKottwitzTraceIdentityStatement` and the same
`CMHarrisKottwitzRegularVanishingStatement`
([RightFrame/HarrisTaylorCMKottwitzRegularStatement](RightFrame/HarrisTaylorCMKottwitzRegularStatement.md)).
