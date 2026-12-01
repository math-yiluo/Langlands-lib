# Integrability of the unfolded Levi pairing of a `Γ'` term

Module `Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableStatement`, namespace
`Langlands.Global`. It states one proposition, `RelativeTruncationGammaTermIntegrableStatement`, and
proves nothing. Imports (all in the Library):

- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the relative
  truncation `ArthurTruncation.relativeTruncation`, the height `ArthurTruncation.height` and the
  conditions on the compact subgroup `K`;
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction` and
  `Langlands.Global.AdelicHarishChandraDecomposition`, for the canonical standard parabolic family,
  `StandardParabolicFamily.finsetIndex` and `StandardParabolicFamily.IsAutomorphicOn`;
- `Langlands.Global.AdelicGroupNormOneFunctorial`, for the norm-one points and the maps
  `AdelicGroupPoints.map`;
- `Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime`, for Arthur's `Γ'`
  (`ArthurRelative.gammaPrime`);
- `Langlands.Global.AdelicIntrinsicStandardFamily`, for the standard parabolic family of a standard Levi
  subgroup `M_Q` (`intrinsicStandardFamily`) and its index `intrinsicStandardIndex`;
- `Langlands.Global.AdelicParabolicPeriodVanishing`, for the norm-one rational points
  `parabolicRationalNormOneSubgroup` of a parabolic subgroup.

## The statement

The data and hypotheses are those of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`: a
number field `F`; a connected reductive `G` (`hG`); a maximal split torus `i` (`hi`) with generic
cocharacter `ν` (`hν`); reflection data `D`; the bijectivity `hρ`; a subgroup `K` of `G(𝔸)` that is a
maximal compact subgroup, satisfies the Iwasawa decomposition `G(𝔸) = P(𝔸) K` for the minimal standard
parabolic (`hK₀`) and for every standard parabolic `P`, and is compatible with every positive torus
setup; a closed matrix embedding `rho : G → GL_N`; and a smooth structure `hsmooth`. Write
`𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, `K_∞ = K.comap (ofInfinite F G)`,
`H_0 = height hi hK₀ hρ` and `‖·‖ = RepresentationGrowth.adelicSourceNorm F G rho`.

The conclusion: there is a real `c₀` with the following property. Let `SQ ⊆ simpleFinset ν hG hi` and
`SR ⊆ SQ`, with standard parabolic subgroups `Q = 𝓕.finsetIndex SQ` and `R = 𝓕.finsetIndex SR`
(`Δ_0^Q = SQ`, `Δ_0^R = SR`), and let `hle : R ≤ Q` (a separate hypothesis; it follows from
`SR ⊆ SQ`). Let `μ_M` be a Haar measure on `M_Q(𝔸)¹ = normOneSubgroup F M_Q`, where `M_Q = 𝓕.M Q`.
Let `φ`, `ψ ∈ 𝒜_Q` be automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)`
(`𝓕.IsAutomorphicOn hsmooth K_∞ rho Q`), `g ∈ G(𝔸)`, `T_1 ∈ 𝔞_0 = V T` with `c₀ < α(T_1)` for every
simple relative root `α`, and `X ∈ 𝔞_0`. Let `ι = 𝓕.l Q ≫ 𝓕.p Q : M_Q → G` be the Levi embedding,
applied to points by `AdelicGroupPoints.map`, and let

`Λ_R = parabolicRationalNormOneSubgroup ((𝓕.intrinsicStandardFamily Q).p (𝓕.intrinsicStandardIndex Q R hle))`

be the group of rational points, inside `M_Q(𝔸)¹`, of the standard parabolic subgroup of `M_Q` with
simple roots `SR`. By `StandardParabolicFamily.intrinsicStandardRootData` this parabolic subgroup is
the preimage of `R` under `ι`, that is `R ∩ M_Q`. Then the function

`x ↦ Λ^{T_1,R} φ(ι(x.out) g) · Γ'^Q_R(H_0(ι(x.out) g) − T_1, X) · conj(ψ(ι(x.out) g))`

on the coset space `Λ_R \ M_Q(𝔸)¹` (`LeftCosetSpace Λ_R`) is integrable for the quotient measure
`LeftCosetSpace.discreteQuotientMeasure Λ_R _ μ_M`. Here `x.out ∈ M_Q(𝔸)¹` is the chosen representative
of the coset `x`, `Λ^{T_1,R} = relativeTruncation hG hi D hK₀ hρ SR T_1`, and
`Γ'^Q_R = ArthurRelative.gammaPrime hG hi ν D SR SQ`, an integer cast to `ℂ`.

The threshold `c₀` depends only on the data before it (`F`, …, `rho`, `hsmooth`, `K_∞`). It does not
depend on `SQ`, `SR`, `μ_M`, `φ`, `ψ`, `g`, `T_1` or `X`.

## Sources

- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, registered as
  `arthur-1981-trace-formula-invariant-form` (PDF page = printed page), §2:
  - p.13: the functions `Γ'_Q(H, X)`, the inversion formula
    `τ̂_Q(H − X) = ∑_{R ⊇ Q} (−1)^{dim(A_R/Z)} τ̂_Q^R(H) Γ'_R(H, X)` and the explicit formula (2.1);
    `Γ'_Q(H, X)` depends only on the projections of `H` and `X` onto `𝔞_Q` and is invariant under `𝔞_G`;
  - p.14, Lemma 2.1 (proof pp.14–15): for `X` in a fixed compact subset of `𝔞_P/𝔞_G`, the support of
    `H ↦ Γ'_P(H, X)`, `H ∈ 𝔞_P/𝔞_G`, lies in a fixed compact set;
  - pp.16–17: the substitution of the inversion formula into the truncated kernel, the rewriting of
    the integral over `(G(ℚ)\G(𝔸)¹) × (P(ℚ)\G(ℚ))` as one over `(Q(ℚ)\G(𝔸)¹) × (P(ℚ)\Q(ℚ))`, and the
    decomposition of the integral over `Q(ℚ)\G(𝔸)¹` into integrals over `N_Q(ℚ)\N_Q(𝔸)`,
    `M_Q(ℚ)\M_Q(𝔸)¹`, `A_Q(ℝ)^0 ∩ G(𝔸)¹` and `K`, which gives formula (2.3);
  - §1, p.9: maximal compact subgroups admissible relative to `M_0`, locally and adelically, and
    their properties (i)–(iii). Property (iii), printed as `K = (N_P(F) ∩ K)·(M_P(F) ∩ K)`, describes
    `K ∩ P(F)`. It adds that `K ∩ L(F)` is a maximal compact subgroup of `L(F)`, admissible relative
    to `M_0`, for every Levi subgroup `L ⊇ M_0`.
- J. Arthur, *An introduction to the trace formula* (2005), in *Harmonic Analysis, the Trace Formula,
  and Shimura Varieties*, Clay Math. Proc. 4, registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (printed page `n` is PDF page `n + 12`):
  - p.14: `G(𝔸)` is the direct product of the real group `G(ℝ)` and `G(𝔸_fin)`;
  - p.16: `G(𝔸)` is the direct product of the normal subgroup `G(𝔸)¹ = {x : H_G(x) = 0}` and
    `A_G(ℝ)^0`;
  - p.24: `G(𝔸) = P(𝔸)K = N_P(𝔸) M_P(𝔸)¹ A_P(ℝ)^0 K` and the continuous map `H_P`, with
    `H_P(nmk) = H_{M_P}(m)`;
  - pp.37–38: Siegel sets `S^G(T_1, ω) = {pak : p ∈ ω, a ∈ A_0(ℝ)^0, k ∈ K, β(H_{P_0}(a) − T_1) > 0,
    β ∈ Δ_0}` for compact `ω ⊆ N_{P_0}(𝔸) M_{P_0}(𝔸)¹`, Theorem 8.1 (`G(𝔸) = G(ℚ) S^G(T_1, ω)`), and
    the sets `S^P(T_1, ω)` defined with `Δ_0^P` in place of `Δ_0`;
  - p.70: the height `‖x‖`, the inequalities (13.2)–(13.4), and rapidly decreasing functions;
  - p.71: Proposition 13.2 (rapid decrease of `Λ^T φ`), proved as Lemma 1.4 of Arthur 1980;
  - p.72, in the proof of Proposition 13.2: `e^{n‖H_{P_0}(a)‖} ≥ c_1 ‖a‖^{nε}`;
  - p.73: the partial truncation `Λ^{T,P_1}` with the sign `(−1)^{dim(A_Q/A_{P_1})}` on the summand of
    `Q`; for `φ ∈ B_loc(P_1(ℚ)\G(𝔸)¹)` the function `Λ^{T,P_1} φ` lies in
    `B_loc(M_{P_1}(ℚ) N_{P_1}(𝔸)\G(𝔸)¹)` (measurable, bounded on compact sets, left invariant).
- J. Arthur, *A trace formula for reductive groups I*, Duke Math. J. 45 (1978), 911–952, registered as
  `arthur-1978-trace-formula-reductive-groups-I` (PDF page = printed page − 910): p.941, the sets
  `S^{P_1}(T_0, ω)` of `pak` (`p ∈ ω`, compact in `N_0(𝔸)M_0(𝔸)¹`; `a ∈ A_0(ℝ)^0`; `k ∈ K`) with
  `α(H_0(a) − T_0) > 0` for `α ∈ Δ_0^{P_1}`, and the choice of `ω` and `T_0` with
  `G(𝔸) = P_1(ℚ) S^{P_1}(T_0, ω)` for every `P_1`.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay Math.
  Proc. 13 (2011), 309–331, registered as `lapid-2011-asymptotic-inner-product-truncated-eisenstein`
  (printed page `n` is PDF page `n + 9`):
  - p.311: the constant term map `φ ↦ φ_P` from `𝒜_G` to `𝒜_P`;
  - p.312: the relative truncation `Λ^{T,P}`, with the sign `(−1)^{dim 𝔞_Q^G}` on the summand of `Q`,
    and the identity `Λ^{T,P} φ = Λ^{T,P} φ_P`;
  - §5.1, pp.317–318: the integral (10) of `Λ^{T,P} φ(g) e^{⟨ω, H_P(g)⟩} τ_P(H_P(g) − T)` over
    `P\G(𝔸)¹`, convergent for `Re ω` sufficiently regular in the negative obtuse chamber, and its
    reduction (p.318) to integrals over `K`, `M\M(𝔸)¹` and `𝔞_P^G` of `Λ^{T,M}` applied to the
    components of `φ_P`;
  - formula (11), p.321: the inner product of two truncated forms is polynomial exponential in `T`.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*, Princeton
  Math. Series 36 (1986), registered as `knapp-1986-representation-theory-semisimple-groups` (printed
  page `n` is PDF page `n + 14`): Proposition 5.28, pp.141–142, the Haar measure of a linear connected
  reductive group in the coordinates `k_1 exp(H) k_2` of the Cartan decomposition.

Provenance: derived. Arthur (1981, pp.16–17) carries out the unfolding for the kernel of the trace
formula, for `G` and `P ⊆ Q`. There the factor `Γ'_Q(H_Q(x) − T_1, T − T_1)` depends only on
`H_Q(x)`, so it comes out of the integral over `M_Q(ℚ)\M_Q(𝔸)¹`. The statement here concerns one term of
the same expansion for the Levi subgroup `M_Q`, written on `G(𝔸)` with the relative truncation. The
term pairs a truncated automorphic form with an untruncated one, at an arbitrary point `g ∈ G(𝔸)`.
Its factor `Γ'^Q_R` depends on the `𝔞_R^Q`-component of `H_0`, which varies over
`(R ∩ M_Q)(F)\M_Q(𝔸)¹`, so the factor stays inside the integral. Lapid's integral (10) is the analogous
integral for `Q = G` with `τ_P` in place of `Γ'`. The threshold and the quantifiers over `μ_M`, `g`, `T_1`
and `X` are formulated here.

## Correspondence with the sources

- *The quotient.* Rational points have norm one, by the product formula, so `Λ_R` is the group
  `(R ∩ M_Q)(F)` of Arthur's quotient `(R ∩ M_Q)(F)\M_Q(𝔸)¹`, the quotient over which the term of `R`
  is integrated after unfolding (Arthur 1981, pp.16–17, with `M_Q` in place of `G`). The integrand is
  evaluated at the representative `x.out`. It does not depend on the representative, because the
  function `m ↦ Λ^{T_1,R} φ(ι(m) g) Γ'^Q_R(H_0(ι(m) g) − T_1, X) conj(ψ(ι(m) g))` is left invariant under
  `Λ_R` (step 1 below). So the Lean function is the function induced on the quotient. The measure
  `discreteQuotientMeasure` is the image of `μ_M` restricted to a Borel fundamental domain `D` of
  `Λ_R`.
- *The function `Γ'`.* `ArthurRelative.gammaPrime hG hi ν D SR SQ H X` is formula (2.1) of
  Arthur 1981 (p.13) for the group `M_Q` and its standard parabolic subgroup `R ∩ M_Q`, written on
  `𝔞_0`: `∑_{SR ⊆ SS ⊆ SQ} (−1)^{|SQ ∖ SS|} τ_R^S(H) τ̂_S^Q(H − X)`. By `ArthurRelative.tau_eq`, the
  factor `τ_R^S(H)` tests `β(H_R) > 0` for `β ∈ SS ∖ SR`, where `H_R` is the projection of `H` to
  `𝔞_R` (`ArthurRelative.levelProjection`). By `ArthurRelative.tauHat_eq`, `τ̂_S^Q(H)` tests `ϖ_β^Q(H) > 0` for
  `β ∈ SQ ∖ SS`. All these forms vanish on `𝔞_0^R` and on `𝔞_Q`. So `Γ'^Q_R(H, X)` depends only on the
  components of `H` and `X` in `𝔞_R^Q`, as Arthur notes for `Γ'_Q` on p.13. The parameter `X` ranges
  over all of `𝔞_0`.
- *The truncation.* `relativeTruncation` carries Arthur's sign `(−1)^{dim(A_Q/A_{P_1})}`
  (Arthur 2005, p.73). Lapid's sign (2011, p.312) differs from it by the factor
  `(−1)^{dim 𝔞_R^G}`, which does not depend on the summand and does not affect integrability.
- *The norm and the forms.* `‖·‖` is the height of the closed embedding `rho`. The Library proves
  that it is bounded below by a positive constant (`ArthurTruncation.exists_pos_le_adelicSourceNorm`)
  and that a fixed multiple of it, `RepresentationGrowth.adelicHeight`
  (`RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm`), is submultiplicative
  (`RepresentationGrowth.adelicHeight_mul_le`); both for `N > 0`. By definition,
  `IsAutomorphicOn` includes moderate growth: `|ψ(y)| ≤ C ‖y‖^{r'}` for all `y ∈ G(𝔸)`
  (`HasModerateGrowthFunction`).

## Why it holds

The following outline explains why the statement is true. This module does not prove it. Take for
`c₀` the threshold of `RelativeTruncationRapidDecayStatement`, whose data and hypotheses are those
listed above. Fix `SQ`, `SR`, `μ_M`, `φ`, `ψ`, `g`, `T_1` and `X`, and put

`Φ(y) = Λ^{T_1,R} φ(y) · Γ'^Q_R(H_0(y) − T_1, X) · conj(ψ(y))`, `y ∈ G(𝔸)`, and `Φ_g(m) = Φ(ι(m) g)`.

The Lean statement allows `N = 0`. Then `rho` is a closed embedding into the trivial group `GL_0`, so
`G`, `M_Q` and `M_Q(𝔸)¹` are trivial. The quotient is a point of finite measure, and every function on
it is integrable. From now on `N > 0`, as the Library lemmas on `‖·‖` quoted above require.

1. *Invariance.* `Φ` is left invariant under `R(F)` and under `N_Q(𝔸)`:
   - `Λ^{T_1,R} φ` is left invariant under `M_R(F) N_R(𝔸)` (Arthur 2005, p.73), which contains
     `R(F) = M_R(F) N_R(F)` and `N_Q(𝔸) ⊆ N_R(𝔸)`;
   - the `𝔞_R`-component of `H_0(y)` is `H_R(y)` (Arthur 2005, p.24, with `𝔞_0 = 𝔞_R ⊕ 𝔞_0^R`). It is
     left invariant under `N_R(𝔸)`, and under `M_R(F)` by the product formula. So the `Γ'` factor is
     left invariant under both groups, by the second item of the correspondence;
   - `ψ` is left invariant under `U_Q(𝔸) M_Q(F) ⊇ Q(F) ⊇ R(F)` and `U_Q = N_Q`.

   The group `Λ_R` maps into `(R ∩ M_Q)(F) ⊆ R(F)`, so `Φ_g` is left invariant under `Λ_R`. The
   statement therefore asserts that `Φ_g` is measurable and that `∫_D |Φ_g| dμ_M < ∞`.
2. *Measurability.* `Λ^{T_1,R} φ` is measurable: `φ` is continuous, left invariant under `R(F)` and
   bounded on compact sets, and Arthur 2005, p.73, places `Λ^{T_1,R} φ` in `B_loc`. By the formula
   for `Γ'` in the correspondence section, the `Γ'` factor is a finite sum of signed products
   `τ_R^S(H_0(y) − T_1) τ̂_S^Q(H_0(y) − T_1 − X)`, one for each `SR ⊆ SS ⊆ SQ`. Each product is the
   indicator function of the intersection of finitely many sets `{y : ℓ(H_0(y)) > c}` with `ℓ` linear
   and `c` real. These are the chamber conditions `β((H_0(y) − T_1)_R) > 0` for `β ∈ SS ∖ SR` and
   `ϖ_β^Q(H_0(y) − T_1 − X) > 0` for `β ∈ SQ ∖ SS`. Since `H_0` is continuous (Arthur 2005, p.24),
   each such set is open, each finite intersection is open, and the `Γ'` factor is Borel. `ψ` is
   smooth, hence continuous, and `m ↦ ι(m) g` is continuous.
3. *Reduction to `g = a_g k_g`.* By `G(𝔸) = Q(𝔸) K` (a hypothesis), `Q = N_Q M_Q` and
   `M_Q(𝔸) = M_Q(𝔸)¹ A_Q(ℝ)^0` (Arthur 2005, pp.16 and 24), write `g = n_g ι(h a_g) k_g` with
   `n_g ∈ N_Q(𝔸)`, `h ∈ M_Q(𝔸)¹`, `a_g ∈ A_Q(ℝ)^0` and `k_g ∈ K`. Since `M_Q(𝔸)` normalizes `N_Q(𝔸)`
   and `Φ` is left `N_Q(𝔸)`-invariant, we get `Φ_g(m) = Φ_1(m h)` with `Φ_1(m) = Φ(ι(m a_g) k_g)`. The
   group `M_Q(𝔸)¹` is unimodular, so right translation by `h` carries `D` to another fundamental domain
   of `Λ_R` and preserves `μ_M`. The integral of a left `Λ_R`-invariant nonnegative function over a
   fundamental domain does not depend on the domain, so `∫_D |Φ_g| = ∫_D |Φ_1|`.
4. *Siegel sets of `M_Q`.* Let `K_Q` be the image of `K ∩ Q(𝔸)` under the projection `Q → M_Q`. It is
   compact. Projecting `G(𝔸) = R(𝔸) K` and `G(𝔸) = P_0(𝔸) K` gives `M_Q(𝔸) = (R ∩ M_Q)(𝔸) K_Q` and
   `M_Q(𝔸) = (P_0 ∩ M_Q)(𝔸) K_Q`. For `K` admissible in Arthur's sense, `K_Q = K ∩ M_Q(𝔸)` is
   admissible for `M_Q` (Arthur 1981, §1, p.9, property (iii)). Reduction theory for `M_Q`, its
   minimal parabolic subgroup `P_0 ∩ M_Q` and its parabolic subgroup `R ∩ M_Q`, whose simple roots are
   `Δ_0^R`, gives a compact set `ω_Q = ω_N ω_M` and a point `T_0 ∈ 𝔞_0` with
   `M_Q(𝔸) = (R ∩ M_Q)(F) S_Q` (Arthur 1978, p.941, applied to `M_Q`). Here `ω_N ⊆ (N_0 ∩ M_Q)(𝔸)` and
   `ω_M ⊆ M_0(𝔸)¹`, and

   `S_Q = {p a k : p ∈ ω_Q, a ∈ A_0(ℝ)^0, k ∈ K_Q, β(H_0(a) − T_0) > 0 for β ∈ Δ_0^R}`.

   If `K_Q` is not admissible, the covering still holds: rewrite a Siegel set for an admissible
   compact subgroup by the Iwasawa decomposition for `K_Q`, move the unipotent part into a compact
   fundamental domain of `(N_0 ∩ M_Q)(F)\(N_0 ∩ M_Q)(𝔸)`, using `(N_0 ∩ M_Q)(F) ⊆ (R ∩ M_Q)(F)`, and
   lower `T_0` by a fixed amount. Rational points have norm one, so `M_Q(𝔸)¹ = Λ_R S_Q¹` with
   `S_Q¹ = S_Q ∩ M_Q(𝔸)¹`, and `pak ∈ M_Q(𝔸)¹` exactly when `H_0(a) ∈ 𝔞_0^Q`. Since `D ⊆ Λ_R S_Q¹`,
   and `μ_M` and `Φ_1` are left `Λ_R`-invariant,

   `∫_D |Φ_1| ≤ ∑_{γ ∈ Λ_R} ∫_{D ∩ γ S_Q¹} |Φ_1| = ∑_{γ ∈ Λ_R} ∫_{γ⁻¹D ∩ S_Q¹} |Φ_1| ≤ ∫_{S_Q¹} |Φ_1|`,

   the sets `γ⁻¹D` being disjoint.
5. *The points of the Siegel set in `G`.* Let `m = pak ∈ S_Q¹` and put `Y = H_0(a) ∈ 𝔞_0^Q`. Choose
   `k̃ ∈ K ∩ Q(𝔸)` with image `k`, so that `ι(k) = n⁻¹ k̃` with `n ∈ N_Q(𝔸)`. As `a_g` is central in
   `M_Q` and `ι(p)`, `ι(a)` and `a_g` normalize `N_Q(𝔸)`, the left `N_Q(𝔸)`-invariance of `Φ` gives
   `Φ_1(m) = Φ(x)` with `x = ι(p) b k'`, `b = ι(a) a_g ∈ A_0(ℝ)^0` and `k' = k̃ k_g ∈ K`. Every
   `β ∈ Δ_0^R ⊆ Δ_0^Q` vanishes on `𝔞_Q`, so `β(H_0(b) − T_0) = β(Y − T_0) > 0`. Hence `x` lies in
   the Siegel set `S^R(T_0, ι(ω_Q))` of `G` (`ArthurTruncation.siegelSet`, with compact factors
   `ι(ω_N)`, `ι(ω_M)` and the compact subgroup `K`). Moreover `H_0(x) = H_0(b) = Y + H_0(a_g)`,
   because `H_0` vanishes on `N_0(𝔸) M_0(𝔸)¹` and is right `K`-invariant (Arthur 2005, p.24).
   Likewise `H_0(ι(m)) = Y`, since `ι(m) = ι(p) ι(a) n⁻¹ k̃`. Write `Y = Y^R + Y_R^Q` with `Y^R ∈ 𝔞_0^R` and `Y_R^Q ∈ 𝔞_R^Q`, and put

   `σ(Y) = ∑_{β ∈ Δ_0^R} (β(Y) − β(T_0))`.

   Every `β ∈ Δ_0^R` vanishes on `𝔞_R ⊇ 𝔞_R^Q ⊕ 𝔞_Q`, so `σ(Y)` depends only on `Y^R`, and on `S_Q¹`
   all its summands are positive. Hence `σ(Y) ≥ 0` on `S_Q¹`. The case `SR = ∅` is allowed: then
   `R = P_0`, `Δ_0^R` is empty, `𝔞_0^R = 0`, `Y^R = 0` and `σ` is identically `0`. Since
   `|β(Y)| ≤ (β(Y) − β(T_0)) + |β(T_0)|` on `S_Q¹`, and `Δ_0^R` is a basis of the dual of `𝔞_0^R`,
   there is `c_4`, depending on `T_0`, with

   (∗) `|Y^R| ≤ c_4 (1 + σ(Y))` for every `m = pak ∈ S_Q¹`.

   The shift by `T_0` is needed: the covering of step 4 may force `β(T_0)` to be very negative, and
   then the unshifted sum `∑_{β ∈ Δ_0^R} β(Y)` can be negative on `S_Q¹`.
6. *Three bounds at `x`.*
   - *`Γ'`, a bound in the `𝔞_R^Q`-direction.* The `𝔞_R^Q`-component of `H_0(x) − T_1` is
     `Y_R^Q − (T_1)_R^Q`. By Lemma 2.1 of Arthur 1981 (p.14), applied to `M_Q` and `R ∩ M_Q` for the
     fixed `X`, the factor `Γ'^Q_R(H_0(x) − T_1, X)` vanishes unless `Y_R^Q` lies in a compact set
     `C_X`. Its absolute value is at most `2^{|SQ ∖ SR|}`.
   - *Rapid decay of `Λ^{T_1,R} φ`.* `Λ^{T_1,R} φ = Λ^{T_1,R} φ_R` (Lapid 2011, p.312), and the constant
     term `φ_R` along `R` of `φ ∈ 𝒜_Q` lies in `𝒜_R`: it is left invariant under `U_R(𝔸) M_R(F)`,
     and smoothness, `K_∞`-finiteness, `𝔷`-finiteness and moderate growth pass to constant terms (as
     for the constant term map of Lapid 2011, p.311). `RelativeTruncationRapidDecayStatement` (Arthur
     2005, Proposition 13.2, p.71, for `M_R`) applies with the truncation parameter `T_1`, the Siegel
     parameter `T_0` and the compact factors above. It gives `r` such that for every `n` there is `B`
     with `|Λ^{T_1,R} φ(x)| ≤ B ‖x‖^r e^{−n ∑_{β ∈ Δ_0^R} β(H_0(x))}` on `S^R(T_0, ι(ω_Q))`. Here
     `∑_{β ∈ Δ_0^R} β(H_0(x)) = σ(Y) + ∑_{β ∈ Δ_0^R} β(T_0)`, because `H_0(x) − Y = H_0(a_g)` lies in
     `𝔞_Q`. So `|Λ^{T_1,R} φ(x)| ≤ B_n ‖x‖^r e^{−n σ(Y)}` with `B_n = B e^{−n ∑_{β ∈ Δ_0^R} β(T_0)}`.
   - *Moderate growth of `ψ`.* `|ψ(x)| ≤ C ‖x‖^{r'}`.

   Since `ι(p)` and `k'` lie in compact sets and `a_g` is fixed, the submultiplicativity of
   `adelicHeight` gives `‖x‖ ≤ c_1 ‖ι(a)‖ ≤ c_2 e^{c_3 |Y|}` (Arthur 2005, p.72). For the height of
   `rho` the second inequality holds because `rho(ι(a))` is conjugate by a fixed rational matrix to a
   diagonal matrix whose entries are the values at `a` of the weights of `rho`. These entries have
   absolute value `e^{O(|Y|)}` at the archimedean places and `1` at the finite places, and the same
   holds for `a⁻¹`. As `‖·‖` is bounded below by a positive constant, `‖x‖^{r + r'} ≤ c e^{c_3 r_+ |Y|}`
   with `r_+ = max(r + r', 0)`. Where the `Γ'` factor does not vanish, `Y_R^Q ∈ C_X`, so (∗) gives
   `|Y| ≤ |Y^R| + |Y_R^Q| ≤ c_4' (1 + σ(Y))`, with `c_4'` depending on `X`. Hence there are a constant
   `c` and `N_1 = c_3 c_4' r_+`, both independent of `n`, with

   `|Φ_1(m)| ≤ c B_n e^{(N_1 − n) σ(Y)} 1_{C_X}(Y_R^Q)` for all `m = pak ∈ S_Q¹`.
7. *Integration.* For `s ≥ 0` let `S(s)` be the set of `m = pak ∈ S_Q¹` with `σ(Y) ≤ s` and
   `Y_R^Q ∈ C_X`, where `Y = H_0(ι(m))`. On `S(s)` we have `|Y| ≤ c_4' (1 + s)`. First,
   `μ_M(S(s)) ≤ c_5 e^{c_6 s}` with `c_5` and `c_6` independent of `s` and `n`:
   - *Passage to `M_Q(𝔸)`.* Fix a compact subset `B` of `A_Q(ℝ)^0` with positive Haar measure. The
     group `M_Q(𝔸)` is the direct product of `M_Q(𝔸)¹` and the central subgroup `A_Q(ℝ)^0`
     (Arthur 2005, p.16, for `M_Q`). So `μ_M` times a Haar measure of `A_Q(ℝ)^0` is a Haar measure `μ_Q`
     of `M_Q(𝔸)`, and `μ_Q(S(s) B) = μ_M(S(s)) vol(B)`.
   - *Shape of `S(s) B`.* `M_Q(𝔸)` is the direct product of `M_Q(F_∞)` and `M_Q(𝔸_fin)` (Arthur 2005,
     p.14, for `M_Q`), and `μ_Q` is the product of Haar measures of the two factors. The elements of
     `S(s) B` are products `p a k b`. Their finite components lie in the compact set `C_f` of finite
     components of `ω_Q K_Q`, because `a` and `b` are archimedean. At the archimedean places,
     `rho ∘ ι` takes `p`, `k`, `b` and their inverses to matrices with bounded entries, and `a^{±1}` to
     matrices with entries of absolute value at most `e^{c(1 + |Y|)}`, as in step 6. Hence
     `S(s) B ⊆ U(t) × C_f` with `t = c' e^{c'' s} ≥ 1`, where `U(t)` is the set of `h ∈ M_Q(F_∞)` such
     that `rho(ι(h))` and `rho(ι(h))⁻¹` have entries of absolute value at most `t`. So
     `μ_Q(S(s) B) ≤ vol(U(t)) vol(C_f)`.
   - *Volume of `U(t)`.* `vol(U(t)) ≤ c t^{d'}` for `t ≥ 1`. The identity component `M^0` of
     `M_Q(F_∞)` has finite index, and `x⁻¹ U(t) ⊆ U(c_x t)` for each of finitely many coset
     representatives `x`, so it suffices to bound the Haar measure of `U(t) ∩ M^0`. The group `M^0` is
     linear connected reductive in Knapp's sense, since the real reductive group `M_Q(F_∞)` has a
     faithful algebraic representation whose image is stable under transpose. Write `h ∈ M^0` as
     `k_1 exp(H) k_2` by its Cartan decomposition, with `H` in the closed positive Weyl chamber of a
     maximal abelian subspace `𝔞` of `𝔭`. In these coordinates Haar measure is
     `∏_{λ ∈ Σ^+} (sinh λ(H))^{dim 𝔤_λ} dk_1 dH dk_2` (Knapp 1986, Proposition 5.28, pp.141–142). Its
     density is at most `e^{2ϱ(H)}`, where `ϱ` is the half-sum of the positive restricted roots counted
     with multiplicity. For `h ∈ U(t)`, `rho(ι(exp H))` and its
     inverse have entries at most `c t`, because `k_1` and `k_2` range over a compact group. The group
     `exp 𝔞` is the identity component of the real points of a maximal `ℝ`-split torus. Diagonalizing
     `rho ∘ ι` on that torus by a fixed matrix gives `e^{±χ(H)} ≤ c t` for every weight `χ`. These
     weights span `𝔞^*`, since `rho ∘ ι` is faithful, so `|H| ≤ c(1 + log t)`. Integrating `e^{2ϱ(H)}`
     over this ball gives the bound.

   For integers `k ≥ 0` let `E_k` be the set of `m = pak ∈ S_Q¹` with `k ≤ σ(Y) < k + 1` and
   `Y_R^Q ∈ C_X`. The sets `E_k` are disjoint and `E_k ⊆ S(k + 1)`. By step 5, `σ(Y) ≥ 0` on `S_Q¹`,
   so the `E_k` cover the set of `m ∈ S_Q¹` with `Y_R^Q ∈ C_X`. The strip `E_0` contains every point
   with `σ(Y) = 0`, which is all of this set when `SR = ∅`. By step 6, `Φ_1` vanishes on `S_Q¹` outside
   `⋃_{k ≥ 0} E_k`. For `n ≥ N_1`, step 6 gives `|Φ_1| ≤ c B_n e^{(N_1 − n) σ(Y)} ≤ c B_n e^{(N_1 − n) k}`
   on `E_k`. Hence

   `∫_{S_Q¹} |Φ_1| dμ_M ≤ ∑_{k ≥ 0} c B_n e^{(N_1 − n) k} μ_M(E_k) ≤ ∑_{k ≥ 0} c B_n e^{(N_1 − n) k} μ_M(S(k + 1)) ≤ c c_5 e^{c_6} B_n ∑_{k ≥ 0} e^{(N_1 + c_6 − n) k}`.

   The series converges once `n > N_1 + c_6`, and `N_1` and `c_6` do not depend on `n`. Since `r` is
   fixed before `n` in `RelativeTruncationRapidDecayStatement`, such an `n` can be chosen. This proves
   `∫_D |Φ_g| < ∞`.

The three ingredients are those named in the sources: for fixed `X`, `Γ'` confines the
`𝔞_R^Q`-component (Arthur 1981, Lemma 2.1); `Λ^{T_1,R} φ` decreases rapidly in the directions of
`𝔞_0^R` on Siegel sets of `M_R` (Arthur 2005, Proposition 13.2); and `ψ` has moderate growth. The
rapid decay absorbs this growth, the growth of the height and the growth of the volumes of the sets
`S(s)`.

## Use

Integrate `∑_{δ ∈ R(F)\Q(F)} Λ^{T_1,R} φ(δ ι(m) g) Γ'^Q_R(H_0(δ ι(m) g) − T_1, X)` against
`conj(ψ(ι(m) g))` over `M_Q(F)\M_Q(𝔸)¹`. Since `Q(F) = M_Q(F) N_Q(F)` and `N_Q(F) ⊆ R(F)`, the cosets
`R(F)\Q(F)` are the cosets `(R ∩ M_Q)(F)\M_Q(F)`. The integral therefore unfolds to the integral over
`(R ∩ M_Q)(F)\M_Q(𝔸)¹` of the function in the statement, as in Arthur 1981, pp.16–17. The integrability
stated here justifies this unfolding. Arthur's inversion formula (1981, p.13, for `M_Q`) expands
`τ̂_{Q'}^Q(H − T_1 − X)` as the sum over `Q' ⊆ R ⊆ Q` of `(−1)^{dim 𝔞_R^Q} τ̂_{Q'}^R(H − T_1)
Γ'^Q_R(H − T_1, X)`. Substitute this in `Λ^{T_1 + X, Q} φ`, whose term of `Q' ⊆ Q` carries Arthur's
sign `(−1)^{dim 𝔞_{Q'}^Q}`. Since `(−1)^{dim 𝔞_{Q'}^Q + dim 𝔞_R^Q} = (−1)^{dim 𝔞_{Q'}^R}` is the sign
of `Q'` in `Λ^{T_1,R}`, the sums over `δ`, summed over `SR ⊆ SQ`, give `Λ^{T_1 + X, Q} φ`. So these
terms give the pairing of `Λ^{T_1 + X, Q} φ` with `ψ` on `M_Q(F)\M_Q(𝔸)¹`, the Levi pairing behind
Lapid's formula (11).

## Scope

The statement concerns the canonical family `ofMaximalSplitTorus`, one pair `R ⊆ Q` of standard
parabolic subgroups, automorphic forms in `𝒜_Q` and one point `g ∈ G(𝔸)` at a time. It asserts
integrability only and gives no bound uniform in `g`, `T_1` or `X`. Nothing is proved here.
