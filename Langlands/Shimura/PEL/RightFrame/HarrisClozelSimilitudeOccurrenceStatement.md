# Rational cohomological similitude occurrence attached to a unitary summand

Module `Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeOccurrenceStatement`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`.

## Setting

The data are those of `ClozelUnitaryDescentStatement`
(`Langlands.Shimura.PEL.RightFrame.HarrisClozelUnitaryDescentStatement`):

* `E` is a totally real field, `F / E` a CM quadratic extension, `L ⊆ F` an imaginary quadratic
  field with an embedding `τ₀ : L → ℂ`, and `D : CentralSimpleUnitaryData E F A (r + 1)` a
  central simple unitary datum of rank `n = r + 1` with `A` finite over `ℚ`;
* `C` are Harris signature charts of `D` for the CM type `harrisCMSection E (algebraMap L F) τ₀`,
  with distinguished real place `C.distinguished`;
* `G` is the similitude group of `σ = D.rationalInvolution` over `ℚ`, with finite adelic points
  `G(𝔸_f) = σ.FiniteAdelicPoints` and local points `G(ℚ_p) = LocalPoints D (rationalPrimePlace p)`;
  `G₀ = D.rationalUnitaryGroupScheme` is its unitary group (multiplier one), with local points
  `G₀(ℚ_p) = PlaceGroupPoints ℚ G₀ (.inr p)` and the inclusion
  `D.unitaryLocalInclusion p : G₀(ℚ_p) → G(ℚ_p)`;
* for `hCST : CentralSplitTorusCharacterStatement` and `hG₀ : IsConnectedReductive G₀`,
  `canonicalL2RightAction ℚ G₀ hCST hG₀` is the right regular representation of `G₀(𝔸)` on
  `L²([G₀])` for the canonical measure (`Langlands.Global.AdelicRestrictionSplitCentreCanonical`);
  a subrepresentation `T₀` is closed irreducible (`HarrisClozel.IsClosedIrreducible`) if it is a
  nonzero closed invariant subspace without proper nonzero closed invariant subspaces;
* `harrisUnitaryPair (r + 1) (E →+* ℝ) C.distinguished` is the pair `(∏_I 𝔤𝔩_n(ℂ), K₀,∞)` of the
  unitary group at the real places (`I = E →+* ℝ`), and
  `D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π emb` says that `emb` embeds the
  `(∏_I 𝔤𝔩_n(ℂ), K₀,∞)`-module `(ρ, π)` into `T₀`, intertwining `ρ` with right translation by
  `K₀,∞` and `π` with the derivative of right translation along the real unitary group
  (`Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair`);
* `C.IsClozelCoefficient wt ξK ξ` says that `(ξK, ξ)` is the finite-dimensional coefficient
  system of Clozel of highest weight `wt` for the unitary group at the real places
  (`Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient`), and
  `harrisUnitaryTensorCohomology ρ π ξK ξ i` is `H^i(∏_I 𝔤𝔩_n(ℂ), K₀,∞; V ⊗ W)`.

For a number field `K` with `j : K → ℂ`, `ℂ ⊗_{K,j} -` is the extension of scalars along `j`.
`D.IsCohomologicalAutomorphicFinitePart C j πf ρ r`
(`Langlands.Shimura.Unitary.SimilitudeCohomologicalForms`) says that `ℂ ⊗_{K,j} πf` is the finite
part of a subrepresentation `π_∞ ⊗ (ℂ ⊗_{K,j} πf)` of the automorphic forms of `G` whose
archimedean part `π_∞` is an irreducible `(𝔤, K_∞)`-module with
`H^r(𝔤, K_∞; π_∞ ⊗ (ℂ ⊗_{K,j} W)) ≠ 0` for the coefficient system given by `ρ`.
`IsRegularHighestWeight (r + 1) ρ` (`Langlands.Shimura.Coefficients.RegularHighestWeight`) says
that `ρ` has a highest weight vector whose combined exponents on the points of multiplier one
are strictly decreasing. `D.clozelCMScalarIdeles L : 𝔸_L^× → G(𝔸)`
(`Langlands.Shimura.Unitary.ClozelCMScalarPoints`) is the inclusion of the scalars of `L`, which
are central in `G`, and `D.adelicPointsContinuousEquiv` splits `G(𝔸)` as `G(ℝ) × G(𝔸_f)`.
`Harris.IsAlgebraic ω` (`Langlands.Global.Arithmetic.HarrisSetup`) says that the Hecke character
`ω` of `L` has the archimedean component of an integral infinity type.

## Statement

`ClozelSimilitudeOccurrenceStatement D C` is the proposition: assume that `D` is a division
datum (`D.IsDivision`) and that `3 ≤ r + 1` or `E` has a real place other than
`C.distinguished`. Let `hCST`, `hG₀` be given and `T₀` a closed irreducible subrepresentation of
`canonicalL2RightAction ℚ G₀ hCST hG₀`. Let `wt : EmbeddingIndex F → Fin (r + 1) → ℤ` be a
regular weight (`wt i` strictly decreasing for every `i`) such that

* (cohomological unitary occurrence) for every complex coefficient system `(ξK, ξ)` on a space
  `W` with `C.IsClozelCoefficient wt ξK ξ`, there are an irreducible `(∏_I 𝔤𝔩_n(ℂ), K₀,∞)`-module
  `(ρ, π)` on a space `V`, a linear map `emb : V → L²` with
  `D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π emb`, and `i` with
  `H^i(∏_I 𝔤𝔩_n(ℂ), K₀,∞; V ⊗ W) ≠ 0`.

Then there are a number field `K` with an embedding `j : K → ℂ`, a representation `πf` of
`G(𝔸_f)` on a `K`-vector space `V`, and an algebraic representation `ρ` of `G ×_ℚ K` on a
finite-dimensional `K`-vector space `W`, such that

1. `πf` is admissible (`Langlands.IsAdmissible`: smooth, with finite-dimensional fixed vectors
   under every open subgroup) and `ℂ ⊗_{K,j} πf` is irreducible;
2. `ρ` is irreducible over the algebraic closure `K̄` and `IsRegularHighestWeight (r + 1) ρ`;
3. `D.IsCohomologicalAutomorphicFinitePart C j πf ρ r`;
4. there is an algebraic Hecke character `ω` of `L` such that for every finite place `u` of `L`,
   every `y ∈ L_u^×` and every `v ∈ V`,
   `1 ⊗ πf(z_y) v = ω_u(y) · (1 ⊗ v)` in `ℂ ⊗_{K,j} V`, where `z_y ∈ G(𝔸_f)` is the finite
   component of `D.clozelCMScalarIdeles L` applied to the idele with component `y` at `u` and `1`
   elsewhere, and `ω_u = ω.finiteComponent u`;
5. for every prime `p`, every smooth representation `πp` of `G(ℚ_p)` over `K` and every
   representation `πaway` of `G(𝔸_f^p) = σ.PrimeToPoints p` over `K` such that `πf` is isomorphic
   to `πp ⊗ πaway` along `G(𝔸_f) ≅ G(ℚ_p) × G(𝔸_f^p)` (`finiteLocalMap` and
   `finiteAdelicPointsSplit`), there is a nonzero `G₀(ℚ_p)`-equivariant linear map from
   `ℂ ⊗_{K,j} πp`, restricted along `D.unitaryLocalInclusion p`, to `T₀` with `G₀(ℚ_p)` acting
   through `AdelicGroupPoints.ofPlace ℚ G₀ (.inr p)`.

The hypothesis on `T₀` is the archimedean clause (ii) of `ClozelUnitaryDescentStatement` for the
weight `wt`. The file states the proposition and does not prove it.

## Origin

Clozel (*Représentations galoisiennes associées aux représentations automorphes autoduales de
`GL(n)`*, Publ. Math. IHÉS 73 (1991), §5.2) starts from a representation `T₀` of the unitary
group obtained by descent and proves (Lemme 5.6, printed p. 137) that there is an irreducible
admissible representation `T` of `G(𝔸)` occurring in `L²(G(ℚ)\G(𝔸), χ)`, with a prescribed
character `χ` on the central scalars of `ℚ`, whose restriction to `G₀(𝔸)` is a discrete sum
containing `T₀`. At the real place he uses `G(ℝ) = S(ℝ) G₀(ℝ)` (`S` the scalars of `ℚ`) and
extends the coefficient system of `T₀` to `G` to obtain `H^*(𝔤, K_∞; T ⊗ ξ) ≠ 0` ((5.18), printed
p. 139); in the CM case (§5.3, printed p. 143) the scalar character is chosen so that the
coefficient action of the real central scalars is inverse to it. On p. 134 he notes, citing
Clozel (*Motifs et formes automorphes: applications du principe de fonctorialité*, in
*Automorphic Forms, Shimura Varieties, and L-functions*, Vol. I, Academic Press, 1990,
Proposition 3.16), that the finite part of such a cohomological `T` is defined over a number
field.

The proposition packages these steps for the Harris division datum: clause 3 is the cohomological
occurrence with the coefficient system and the finite part over a common number field `K`;
clause 4 records the central character of `T` on the scalars of `L` (the scalars of `ℚ` are
those Clozel fixes); clause 5 is the local form of "the restriction of `T` to `G₀(𝔸)` contains
`T₀`". The selection of `T` and the choice of the degree `r` and of the regular coefficient over
`K` are derived; the formulation is not Clozel's.

## Why it holds

The following outlines a proof from the Library and the cited literature.

1. **A similitude summand.** The Library theorem
   `exists_clozelSimilitudeSummand_projectedRestriction`
   (`Langlands.Shimura.Unitary.ClozelFiniteScalarRestriction`) gives `e ≤ 1`, a Hecke character
   `χ` of `ℚ` with `χ_∞(t) = t^e` and `|χ| = ‖·‖^e`, an irreducible subrepresentation `V_T` of the
   `L²` of `G` with unitary scalar character `ψ = χ / |χ|`, and a vector `w ∈ V_T`, finite for a
   compact subgroup of `G(ℝ)` and fixed by a compact open subgroup of `G(𝔸_f)`, whose restriction
   to `G₀(𝔸)` followed by the orthogonal projection to `T₀` is nonzero. This projected
   restriction `R` (`clozelProjectedFiniteScalarRestriction`) is defined on the vectors of the
   scalar-character `L²` that are smooth under `G(𝔸_f)`, and it is `G₀(𝔸)`-equivariant on that
   domain (`clozelProjectedFiniteScalarRestriction_unitaryTranslate`). Projected restriction is
   the formulation used here to detect the unitary constituent; Clozel's Lemme 5.6 itself asserts
   that the restriction of `T` to `G₀(𝔸)` is a discrete sum containing `T₀`.
2. **Factorization.** The smooth `K_∞`-finite vectors of `V_T` form an irreducible
   `(𝔤, K_∞) × G(𝔸_f)`-module `π_∞ ⊗ π_{f,ℂ}` with `π_{f,ℂ}` irreducible and admissible
   (admissibility from the compactness of `A_G G(ℚ)\G(𝔸)`, `D` being a division algebra). These
   vectors are smooth under `G(𝔸_f)`, so `R` is defined on them; they are dense in each space of
   vectors fixed by a compact open subgroup, on which `R` is continuous, so `R` is nonzero on
   `π_∞ ⊗ π_{f,ℂ}`. The full group `G₀(ℝ)` need not preserve `K_∞`-finite vectors, so on this
   module only the following equivariance is used: `G(𝔸_f)` commutes with `G(ℝ)` and preserves
   the smooth `K_∞`-finite vectors, hence for every prime `p` the restriction of `R` to
   `π_∞ ⊗ π_{f,ℂ}` is `G₀(ℚ_p)`-equivariant, `G₀(ℚ_p)` acting through `G(𝔸_f)`; likewise `R`
   commutes with `K₀,∞ ⊆ K_∞` and, by differentiating translates of smooth vectors, with the
   Lie algebra of the unitary group at the real places.
3. **Twist.** `T = V_T ⊗ |ν|^{e/2}` has central character `χ` on the scalars of `ℚ`; on `G₀(𝔸)`
   the twist is trivial, so `R` is unchanged.
4. **Archimedean component.** For a fixed vector of `π_{f,ℂ}`, step 2 embeds the restriction of
   `π_∞` to the pair `(∏_I 𝔤𝔩_n(ℂ), K₀,∞)` into `T₀` compatibly with the actions. The archimedean
   component of the irreducible unitary representation `T₀` is determined by `T₀` up to
   isomorphism (restricted tensor product decomposition, Clozel 1991, Proposition 4.11, printed
   pp. 129–130), so by the hypothesis on `T₀` this restriction has nonzero cohomology with every
   coefficient system of Clozel for `wt`. Over a number field there is an algebraic
   representation `ξ` of `G` whose restriction to the unitary group is such a coefficient system,
   with the real scalars acting by `t ↦ t^w` for a prescribed integer `w` (Clozel 1991, p. 134,
   (5.7) on p. 135, and the extension to `G` on p. 143); the parity constraint linking `w` and `e`
   is computed in `Langlands.Shimura.Unitary.ClozelCoefficientParity`. Choose `w` so that the
   real scalars act on `ξ` by the inverse of their action on `π_∞` (Clozel 1991, (5.18), printed
   p. 139, and §5.3 after (5.33), printed p. 143). Then the positive real scalars and their Lie
   generator act trivially on `π_∞ ⊗ ξ`, and the Library equivalence
   `actualUnitaryRelativeCohomologyEquiv`
   (`Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology`) identifies the relative
   cohomology for `D.archimedeanPair C` with that of the norm-one pair. Through the chart of `C`,
   the norm-one pair is `harrisUnitaryStabilizerPair`, whose compact group `K_c` is identified
   with `K₀,∞` by `harrisUnitaryCompactComparison`
   (`Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison`, the identity on matrices), with
   the same Lie algebra `∏_I 𝔤𝔩_n(ℂ)` and compatible adjoint actions; hence the cohomology of the
   pair `(∏_I 𝔤𝔩_n(ℂ), K₀,∞)` computes it, and `H^*(𝔤, K_∞; π_∞ ⊗ ξ) ≠ 0`.
   Since `wt` is regular and `π_∞` is unitary up to the twist, this cohomology is concentrated in
   the middle degree, which is `r` for the Harris signature (Kottwitz 1992, Invent. Math. 108,
   printed p. 658, first paragraph; Vogan–Zuckerman 1984, Theorems 5.5–5.6, printed pp. 74–75).
5. **Rationality.** `D` being a division algebra, the Shimura varieties of `G` are compact and
   Matsushima's formula places `π_{f,ℂ}` in `H^r` of these varieties with coefficients in the
   local system of `ξ`; this cohomology is the complexification of the Betti cohomology with
   coefficients over the number field of definition of `ξ`, and the Hecke operators preserve
   that rational structure (Clozel 1991, printed p. 134). The finite-field model argument of
   Clozel 1990 (*Motifs et formes automorphes*, Proposition 3.16, printed pp. 121–123) then gives
   a number field `K` with `j : K → ℂ`, over which `ρ = ξ` is defined and absolutely irreducible,
   and a `K`-form `πf` of `π_{f,ℂ}`: `ℂ ⊗_{K,j} πf ≅ π_{f,ℂ}`. Fixed vectors commute with the
   extension of scalars, so `πf` is admissible; this gives clauses 1–3.
6. **Central character.** The scalars of `L` are central in `G(𝔸)` and `L^× ⊆ G(ℚ)`; they act on
   the irreducible `T` by a Hecke character `ω` of `L`, and by Schur's lemma for the irreducible
   admissible `π_{f,ℂ}` (of countable dimension) each `z_y` acts on `ℂ ⊗_{K,j} πf` by the scalar
   `ω_u(y)`. On the archimedean scalars `(L ⊗ ℝ)^× = ℂ^×`, connected and central, the nonvanishing
   of `H^r(𝔤, K_∞; π_∞ ⊗ ξ)` forces `ω_∞` to be the inverse of the character `z ↦ z^a z̄^b` by
   which `ρ` acts (Wigner's lemma), so `ω` is algebraic: clause 4.
7. **Local occurrence.** Given `πf ≅ πp ⊗ πaway`, identify `π_∞ ⊗ π_{f,ℂ}` with
   `π_∞ ⊗ (ℂ ⊗ πp) ⊗ (ℂ ⊗ πaway)`. By step 2 the restriction of `R` to this module is
   `G₀(ℚ_p)`-equivariant, `G₀(ℚ_p)` acting on the middle factor through `G(ℚ_p)` and on `T₀`
   through the place inclusion; it is nonzero, hence nonzero on some pure tensor `x ⊗ v ⊗ y`.
   Fixing `x` and `y`, `v ↦ R(x ⊗ v ⊗ y)` is a nonzero `G₀(ℚ_p)`-equivariant map from
   `ℂ ⊗_{K,j} πp` restricted to `G₀(ℚ_p)` to `T₀`: clause 5, at every prime `p`.
