# Relative ray growth of constant terms from Siegel chamber growth

Module `Langlands.Global.AdelicSquareIntegrableInducedRayGrowthReduction`.

| Declaration | Kind |
| --- | --- |
| `StandardParabolicFamily.hasSiegelChamberGrowth_constantTerm_of_radicalInvariant` | private theorem |
| `StandardParabolicFamily.constantTerm_rayGrowth_of_siegelChamberGrowth` | theorem |
| `SquareIntegrableInducedChamberGrowthStatement` | definition (`Prop`) |
| `SquareIntegrableInducedRayGrowthReductionStatement` | definition (`Prop`) |
| `squareIntegrableInducedRayGrowthReduction` | theorem, proves `SquareIntegrableInducedRayGrowthReductionStatement` |

All declarations are proved, using only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Notation

`fam` is a compatible standard parabolic family of `G` over a number field `F`, with maximal
split torus `fam.T`. `(fam.T, fam.i, fam.ν, T₀, j)` is an algebraic Siegel setup of `G`
(`IsSiegelAlgebraicSetup`) with positive torus `T₀⁺ = intrinsicSubgroup F T₀`, positive map
`a_G = positiveMap`, Siegel modulus `δ = siegelModulus` and simple-root logarithms
`log|β(r)| = characterLog F T₀.toGrp r (j ≫ β)`. `rho : G → GL_N` is a matrix representation
with adelic height `H = adelicHeight F G rho`. For a standard index `Q`, `P_Q` is the standard
parabolic, `U_Q` its unipotent radical (embedded by `fam.iU Q ≫ fam.p Q`), `φ_Q =
fam.constantTerm Q φ` the constant term along `P_Q`, `δ_{P_Q}^{1/2} = fam.halfModulus Q` and
`fam.positiveSplitComponent Q` the positive split component of `P_Q`.

`fam.HasSiegelChamberGrowth j rho f` (module `Langlands.Global.AdelicSiegelConstantTermGrowth`)
says: for every threshold `t` and compact `Ω ⊆ G(𝔸)` there are `m` and `C ≥ 0` with
`|f(a_G(a) w)| ≤ C δ(a)^{1/2} (1 + log H(a_G(a)))^m` for `a` in the weak simple-root chamber of
threshold `t` and `w ∈ Ω`.

## Statements

`SquareIntegrableInducedChamberGrowthStatement`: for a number field `F`, an affine group scheme
`G` locally of finite type, a maximal compact `K ⊆ G(𝔸)`, a matrix representation `rho`, smooth
structure data `hsmooth`, `hcalc`, a compatible family `fam` with `P_∅(𝔸) K = G(𝔸)`
(`IsIwasawaCompact (fam.p fam.bot) K`), a standard index `J` and a square-integrable inducing
form `φ ∈ A²_{P_J}` (`IsSquareIntegrableInducedForm`), `φ` has Siegel chamber growth
`fam.HasSiegelChamberGrowth j rho φ` for every algebraic Siegel setup `(fam.T, fam.i, fam.ν,
T₀, j)` of `G`.

`SquareIntegrableInducedRayGrowthReductionStatement`: `SquareIntegrableInducedChamberGrowthStatement`
implies the following relative ray bound. Let `K` be a maximal compact subgroup with
`P_∅(𝔸) K = G(𝔸)` whose intersections with the standard Levi subgroups are maximal compact,
let `rho` be a closed matrix embedding, `φ ∈ A²_{P_I}` (with the smooth structure
`adelicDifferentialCommutator_of_smooth`), `Q ≤ I`, `α` a simple root in `I` but not in `Q`,
`(fam.T, fam.i, fam.ν, T₀, j)` an algebraic Siegel setup, and `r ∈ T₀⁺` with
`log|β(r)| = 0` for the simple roots `β ≠ α`, `log|α(r)| > 0`, and `r^n` in the weak chamber
of threshold one for every `n`. For every `a` in the positive split component of `P_Q` with
`p(a) = a_G(r)` and every `g ∈ G(𝔸)` there are `C` and `k` with

`|φ_Q(p(a)^n g)| ≤ C |δ_{P_Q}^{1/2}(a)|^n (1 + n)^k` for all `n ∈ ℕ`.

The proof uses the maximality of `K` in `G(𝔸)` (to apply the chamber growth hypothesis to
`φ`), the closedness of `rho`, `Q ≤ I`, the setup, the chamber condition on the powers of `r`,
and `p(a) = a_G(r)`. The remaining hypotheses (maximality of the Levi intersections of `K`, the
membership conditions `α ∈ I`, `α ∉ Q`, and the vanishing and positivity conditions on the
logarithms `log|β(r)|`, `log|α(r)|`) are not used. They are carried so that the bound has the
form in which it is applied to the exponents of `φ_Q` through the fundamental relative rays
(`StandardParabolicFamily.exists_siegelFundamentalRays`, module
`Langlands.Global.AdelicSiegelSplitRays`).

## Proofs

`hasSiegelChamberGrowth_constantTerm_of_radicalInvariant`: if `f` has Siegel chamber growth and
`f(q g) = f(g)` for the rational points `q ∈ U_Q(F)` (`rationalImage F (fam.iU Q ≫ fam.p Q)`),
then `φ_Q = fam.constantTerm Q f` has Siegel chamber growth. The proof is that of the Library's
`StandardParabolicFamily.hasSiegelChamberGrowth_constantTerm`, which assumes invariance under all
of `G(F)` but uses it only for `U_Q(F)`. The rational quotient `U_Q(F) \ U_Q(𝔸)` is compact with
a compact set `E` of representatives (`ArthurTruncation.exists_compact_radical_representatives`)
and carries the normalized probability Haar measure. The radical lies in the minimal standard
unipotent subgroup, and the conjugates `a_G(a)⁻¹ u a_G(a)` (`u ∈ E`, `a` in the chamber of
threshold `t`) stay in one compact set `E'` (`exists_isCompact_conj_unipotent`). Writing
`u a_G(a) w = a_G(a) (a_G(a)⁻¹ u a_G(a)) w`, the integrand at each coset is bounded by the chamber
bound of `f` on the compact set `E' Ω`, and a probability average of a function bounded by a
constant is bounded by the same constant.

`constantTerm_rayGrowth_of_siegelChamberGrowth`: under the same invariance, for `r` with all
powers in the weak chamber of threshold one and `a` in the positive split component of `P_Q`
with `p(a) = a_G(r)`, the bound `|f_Q(p(a)^n g)| ≤ C |δ_{P_Q}^{1/2}(a)|^n (1 + n)^k` holds.

- If `N = 0`, the closed embedding `G(𝔸) → GL_0(𝔸)` makes `G(𝔸)` a subsingleton
  (`subsingleton_adelicGroupPoints_of_rank_zero`). As `p : P_Q → G` is a closed immersion
  (`fam.isClosedImmersion_p`), `P_Q(𝔸) → G(𝔸)` is injective (`isClosedEmbedding_map`), so
  `a = 1` and `δ_{P_Q}^{1/2}(a) = 1`. Every value of `f_Q` equals `f_Q(g)`, and `C = |f_Q(g)|`,
  `k = 0` work.
- If `N > 0`, the previous theorem gives chamber growth of `f_Q`, and the Library's
  `StandardParabolicFamily.hasRayGrowth_of_siegelChamberGrowth` (module
  `Langlands.Global.AdelicSiegelExponentSubunitarity`, with
  `standardNestedHalfModulusCompatibility`) turns chamber growth at threshold one into the
  bound on the powers of `p(a) = a_G(r)`: the height of `a_G(r)^n` grows at most geometrically,
  so `1 + log H` grows at most linearly in `n`, and `δ(r^n)^{1/2} = |δ_{P_Q}^{1/2}(a)|^n`.

`squareIntegrableInducedRayGrowthReduction`: apply the chamber growth hypothesis to `φ ∈ A²_{P_I}`
with `hcalc = adelicDifferentialCommutator_of_smooth`. The form `φ` is left invariant under the
group `U_I(𝔸) M_I(F)` (the first component of `IsSquareIntegrableInducedForm`), which contains
`U_Q(F)` for `Q ≤ I` (`StandardParabolicFamily.rationalRadicalImage_le_of_le`). The previous
theorem then gives the bound.

## Relation to the sources

The bound is the growth estimate of the constant term along a ray in the proof of necessity of
Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107, Proposition 3.6,
p. 13: from `|φ(exp(tX) g)| ≪ e^{ρ(tX)} (1 + t)^d` one gets
`|φ_P(exp(tX) g)| ≪ e^{ρ(tX)} (1 + t)^d`, from which the exponents of `φ_P` are tested. Delorme
obtains the constant-term bound from the decay of `φ − φ_P` (Mœglin–Waldspurger, Lemma I.2.10).
The proof here instead averages the chamber bound of `φ` over the compact quotient
`U_Q(F) \ U_Q(𝔸)`. E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series* (2011), Lemma 6 (printed p. 322), uses the signs of the exponents of
`φ ∈ A²_P` given by Mœglin–Waldspurger I.4.11 to control the exponents (13) of the constant
terms of Eisenstein series. Testing the exponents of `φ_Q` against a bound of the form proved
here gives the non-strict form of these signs.
