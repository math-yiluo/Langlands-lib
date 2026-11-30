# Relatively truncated automorphic forms are rapidly decreasing on Siegel sets

Module `Langlands.Global.AdelicRelativeTruncationRapidDecayStatement`, namespace
`Langlands.Global`. It states one proposition, `RelativeTruncationRapidDecayStatement`, and
proves nothing. Imports:

- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, which
  brings in the relative truncation `ArthurTruncation.relativeTruncation`, the height
  `ArthurTruncation.height` and the four conditions on the compact subgroup `K` (they are the
  conditions on `K` in `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`);
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction`, for the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` and, through its import
  `Langlands.Global.AdelicLeadingCuspidalComponents`, the automorphic forms
  `StandardParabolicFamily.IsAutomorphicOn`;
- `Langlands.Global.AdelicHarishChandraDecomposition`, for `StandardParabolicFamily.finsetIndex`;
- `Langlands.Global.ArthurSiegelSets`, for the Siegel sets `ArthurTruncation.siegelSet` and,
  through its imports, the height `RepresentationGrowth.adelicSourceNorm`.

## Sources

- J. Arthur, *An introduction to the trace formula*, in *Harmonic analysis, the trace formula,
  and Shimura varieties*, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (PDF page = printed page + 12):
  - Proposition 13.2(a), printed p.71: "If `φ ∈ C^∞(G(ℚ) \ G(𝔸)^1)` is uniformly tempered, the
    function `Λ^T φ` is rapidly decreasing"; part (b), p.71, is the version for measurable
    families `φ(ω, x)`, and its proof (pp.71–73) is that of Lemma 1.4 of Arthur 1980;
  - p.70: the height `‖x‖ = ‖r(x)‖` of a rational embedding `r : G → GL(m)`, and the definition of
    rapid decrease: for every `N` and every Siegel set `S = S^G(T_1)` there is `C` with
    `|φ(x)| ≤ C ‖x‖^{−N}` for `x ∈ S ∩ G(𝔸)^1`; the definition of uniformly tempered functions;
  - Proposition 13.1, printed p.68 ((b) `Λ^T ∘ Λ^T = Λ^T`; (c) self-adjointness), with its proof
    and the remark that `Λ^T` extends to an orthogonal projection of `L²(G(ℚ) \ G(𝔸)^1)` on p.69;
  - p.73: the relative truncation `Λ^{T,P_1}`, which takes functions on `P_1(ℚ) \ G(𝔸)^1` to
    functions on `M_{P_1}(ℚ) N_{P_1}(𝔸) \ G(𝔸)^1`, a sum over `P_0 ⊆ Q ⊆ P_1` and
    `δ ∈ Q(ℚ) \ P_1(ℚ)` with the sign `(−1)^{dim(A_Q/A_{P_1})}`, the sign of
    `ArthurTruncation.relativeTruncation`;
  - p.24: the choice of a suitable maximal compact subgroup `K`.

  Arthur defines `Λ^T` for "suitably regular" `T ∈ 𝔞_0^+` (p.68).
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85):
  - Lemma 1.4, stated on pp.95–96 and proved on pp.96–97: the estimate of rapid decrease of
    `Λ^T φ` on a Siegel set, for measurable families of functions;
  - Lemma 1.3, stated on pp.91–92 and proved on p.92: `(Λ^T φ_1, φ_2) = (φ_1, Λ^T φ_2)` for
    `φ_1` slowly increasing and `φ_2` rapidly decreasing; the remark after its proof (p.92) says
    that `Λ^T` extends to an orthogonal projection of `L²(G(ℚ) \ G(𝔸)^1)`.
- J. Arthur, *A trace formula for reductive groups I: terms associated to classes in `G(ℚ)`*,
  Duke Math. J. 45 (1978), 911–952, registered as
  `arthur-1978-trace-formula-reductive-groups-I`, §6, printed p.941: for a compact subset `ω`
  of `N_0(𝔸) M_0(𝔸)^1` and a parabolic subgroup `P_1`, the Siegel set `S^{P_1}(T_0, ω)` is the
  set of `p a k` with `p ∈ ω`, `a ∈ A_0(ℝ)^0`, `k ∈ K` and `α(H_0(a) − T_0) > 0` for every
  `α ∈ Δ_0^{P_1}`.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  in *On certain L-functions*, Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9):
  - §2, printed p.312: the truncation `Λ^T` and the relative truncation `Λ^{T,P}` on functions
    on `P \ G(𝔸)`, and the identity `Λ^{T,P} φ = Λ^{T,P} φ_P`. Lapid prints the sign
    `(−1)^{dim 𝔞_Q^G}` in the relative truncation. Arthur (2005, p.73) and
    `ArthurTruncation.relativeTruncation` use `(−1)^{dim 𝔞_Q^P}` (`(−1)^{|SP ∖ SQ|}` in Lean).
    The two differ by the factor `(−1)^{dim 𝔞_P^G}`, which does not depend on `Q`, so the
    absolute values bounded here are the same for both conventions;
  - §5.1, printed p.318: the expansion `φ_P(g) = ∑_i e^{⟨λ_i, H_P(g)⟩} Q_i(H_P(g)) ψ_i(g)` and the
    reduction of integrals of `Λ^{T,P} φ` over `P \ G(𝔸)^1` to the truncations
    `Λ^{T,M} ψ_i(m k)` on `M \ M(𝔸)^1`;
  - §5.2, printed p.320: the integrals `I_P(φ, ψ, χ_C, T, ω)` of products of relatively
    truncated forms;
  - printed p.321: Lemma 5, whose first part is proved "using (8), (9) and the fact that `Λ^T` is
    a projection", and formula (11), the polynomial exponential dependence on `T` of
    `∫_{G \ G(𝔸)^1} Λ^T φ(g) conj(Λ^T ψ(g)) dg`, for which Lapid refers to Lapid–Rogawski 2003,
    Proposition 8.4.1.

Provenance: derived. Arthur proves rapid decrease for functions on `G(ℚ) \ G(𝔸)^1` and for
the truncation `Λ^T` of `G`. The statement applies his result to the Levi subgroup `M_R` of a
standard parabolic subgroup `R` and writes it on `G(𝔸)`: with the relative truncation
`Λ^{T,R}` (Arthur 2005, p.73; Lapid 2011, p.312) of an automorphic form on
`R(F) U_R(𝔸) \ G(𝔸)`, and on the Siegel sets `S^R(T_1, ω)` of Arthur 1978, §6, which impose
`β(H_0(a) − T_1) > 0` only for `β ∈ Δ_0^R`. In the directions of `𝔞_R` and of the compact
factors the function is not small, and the bound allows a fixed power of the height there.

## The statement

`RelativeTruncationRapidDecayStatement` quantifies over: a number field `F`; a connected
reductive `G` (`hG`); a maximal split torus `i` (`hi`) with generic cocharacter `ν` (`hν`);
reflection data `D`; the bijectivity `hρ` of the restriction of characters of the minimal
standard parabolic subgroup to the torus; a subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` (maximal compact; Iwasawa for the
minimal standard parabolic subgroup, `hK₀`; Iwasawa for every standard parabolic subgroup;
compatible with the positive torus of every Siegel setup); a closed matrix embedding
`rho : G → GL_N`; and a smooth structure `hsmooth` of relative dimension `d`. Write
`𝓕 = ofMaximalSplitTorus hG i hi ν hν`, `K_∞ = K ∩ G(F_∞)` (`K.comap (ofInfinite F G)`),
`H_0 = height hi hK₀ hρ` (the height `G(𝔸) → 𝔞_0 = V T` defined with `K`) and
`‖x‖ = RepresentationGrowth.adelicSourceNorm F G rho x`.

The conclusion: there is a real `c₀` such that for

- every `SR ⊆ simpleFinset ν hG hi` (the standard parabolic subgroup `R = 𝓕.finsetIndex SR`,
  with `Δ_0^R = SR`),
- every `φ : G(𝔸) → ℂ` with `𝓕.IsAutomorphicOn hsmooth K_∞ rho R φ` (an automorphic form on
  `R(F) U_R(𝔸) \ G(𝔸)`: left invariant, smooth, `K_∞`-finite, `𝔷`-finite, of moderate growth),
- every `T ∈ V T` with `c₀ < α(T)` for every `α ∈ simpleRelativeRoots i ν`,
- every compact factor datum `C` (`ω = Ω_N Ω_M`, `Ω_N ⊆ N_0(𝔸)`, `Ω_M ⊆ M_0(𝔸)^1`) with
  `C.compactSubgroup = K`, and every `T_1 ∈ V T`,

there is `r : ℝ` such that for every `n : ℕ` there is `B : ℝ` with

`‖Λ^{T,R} φ(x)‖ ≤ B · ‖x‖^r · exp(−n ∑_{β ∈ SR} β(H_0(x)))`

for every `x` in the Siegel set `siegelSet hi hK₀ hρ C SR T_1 = S^R(T_1, ω)`. Here
`Λ^{T,R} φ = relativeTruncation hG hi D hK₀ hρ SR T φ`, `β(H) = eval T β H`, and `‖x‖^r` is the
real power.

The threshold `c₀` depends only on the data before it, not on `R`, `φ`, `T` or the Siegel set.
The exponent `r` may depend on `R`, `φ`, `T`, `C` and `T_1`, but not on `n`; `B` may depend on
everything before it, including `n`.

## Correspondence with the sources

- *The exponential factor and Arthur's rapid decrease on `M_R(𝔸)^1`.* Let
  `x = n m a k ∈ S^R(T_1, ω)`. Then `H_0(x) = H_0(a)`. Write `a = a^R a_R` with `H_0(a^R)` in
  `𝔞_0^R` and `a_R` in the split component `A_R(ℝ)^0` of the centre of `M_R`, and `n = n_R n^R`
  with `n_R ∈ U_R(𝔸)` and `n^R ∈ N_0(𝔸) ∩ M_R(𝔸)`. The roots `β ∈ Δ_0^R` vanish on `𝔞_R`, so
  `∑_{β ∈ Δ_0^R} β(H_0(x)) = ∑_{β ∈ Δ_0^R} β(H_0(a^R))`, and the condition defining the Siegel
  set says that `y = n^R m a^R` lies in a Siegel set of `M_R(𝔸)^1` for the minimal parabolic
  subgroup `P_0 ∩ M_R` and the compact subgroup `K_R` of step 2 below. On such a Siegel set
  the forms `β ∈ Δ_0^R` are coordinates on `𝔞_0^R` bounded below by `β(T_1)`, so
  `exp ∑_{β ∈ Δ_0^R} β(H_0(a^R))` and the height of `y` bound each other up to constants and
  powers. A bound by `exp(−n ∑_{β} β(H_0(x)))` for every `n`
  is therefore Arthur's bound by `‖y‖^{−N}` for every `N`, that is, rapid decrease on
  `M_R(𝔸)^1` (Arthur 2005, p.70, for `M_R`). For `SR = Δ_0` and `x ∈ G(𝔸)^1`, the same
  comparison makes the bound equivalent to Arthur's rapid decrease of `Λ^T φ` on `S^G(T_1, ω)`.
- *The factor `‖x‖^r`.* On `S^R(T_1, ω)` the component `H_R(a_R)` of `H_0(x)` is not bounded,
  and in this direction `φ` behaves like a polynomial exponential function of `H_R(a_R)`, with
  exponents fixed by `φ`; the compact factors `n`, `m`, `k` also enter. The factor `‖x‖^r`
  absorbs this growth: `‖x‖` grows exponentially in `|H_0(x)|` on the Siegel set, so a fixed
  power of `‖x‖` dominates the exponentials of `φ` in `H_R(a_R)`.
- *Why `r` comes before `n`.* On the Siegel set, `exp ∑_{β ∈ Δ_0^R} β(H_0(x)) ≤ c ‖x‖^M` for
  constants `c`, `M`. If `r` were allowed to depend on `n`, the choice `r = r_0 + nM` would
  make the bound follow from a polynomial bound `‖Λ^{T,R} φ(x)‖ ≤ B ‖x‖^{r_0}` alone, with no
  decay. With `r` fixed first, the statement says that the decay in the directions of `𝔞_0^R`
  beats every power of `‖x‖` while the allowed growth stays fixed. This is what makes the bound
  usable: multiplied by a function of moderate growth `‖x‖^{r'}`, the product is still bounded by
  `B ‖x‖^{r + r'} exp(−n ∑_{β} β(H_0(x)))` for every `n`, and it is integrable over the
  `𝔞_0^R`-directions of a Siegel set when the `𝔞_R`-component of `H_0(x)` stays in a bounded set.
- *Uniformly tempered functions.* Arthur's hypothesis (one exponent `N_0` for all derivatives)
  holds for automorphic forms on `M_R(F) \ M_R(𝔸)^1`, such as the functions `ψ_{ij}` of step 4
  below. In the Library this is `HasAdelicUniformModerateGrowth`, the hypothesis of
  `ArthurTruncation.IsTruncationRapidDecay` (module `Langlands.Global.ArthurSiegelSetsStatement`).
- *Sufficiently regular `T`.* Arthur's "suitably regular" `T` is here a translate
  `{α(T) > c₀ for all α ∈ Δ_0}` of the positive chamber, with one `c₀` for all `R` and `φ`. In
  `IsTruncationRapidDecay`, the corresponding property of the truncation `Λ^T` of `G`, the
  threshold also comes before the function.

## Why it is true

The following outline explains the statement; nothing is proved here. Write `π : R → M_R` for
the projection with kernel `U_R`.

1. *Invariance of `Λ^{T,R} φ`.* The summands of `Λ^{T,R} φ` are not separately invariant under
   `R(F)`; the sum is. Let `Q ⊆ R`. The function `y ↦ φ_Q(y) τ̂_Q^R(H_Q(y) − T)` is left
   invariant under `Q(F)`. The constant term `φ_Q` is left `Q(F)`-invariant because `φ` is left
   `R(F)`-invariant, and `H_Q` is because `H_Q(γ) = 0` for `γ ∈ Q(F)`. So the summand indexed
   by `δ ∈ Q(F) \ R(F)` is well defined. For `γ ∈ R(F)`, right multiplication `δ ↦ δγ` permutes
   `Q(F) \ R(F)`, so `Λ^{T,R} φ(γ x) = Λ^{T,R} φ(x)`. The Library proves this as
   `ArthurTruncation.relativeTruncation_rationalParabolic_mul`, in the module
   `Langlands.Global.ArthurTruncationCancellationProof`. Left invariance under `U_R(𝔸)` holds
   summand by summand. For `u ∈ U_R(𝔸)` and `δ ∈ R(F)`, `δ u = (δ u δ^{-1}) δ` with
   `δ u δ^{-1} ∈ U_R(𝔸) ⊆ U_Q(𝔸)`, since `U_R` is normal in `R` and contained in `U_Q`. Both
   `φ_Q` and `H_Q` are left `U_Q(𝔸)`-invariant.
2. *The compact subgroup of `M_R`.* Let `K_R = π(R(𝔸) ∩ K)`, a compact subgroup of `M_R(𝔸)`.
   It gives an Iwasawa decomposition `M_R(𝔸) = (P_0 ∩ M_R)(𝔸) K_R`. To see this, write
   `m ∈ M_R(𝔸)` as `m = p k` with `p ∈ P_0(𝔸)` and `k ∈ K`. Then `k = p^{-1} m` lies in
   `R(𝔸) ∩ K`, and `m = π(m) = π(p) π(k)`. The heights agree as well. Let `Q ⊆ R` and
   `m = p' k'` with `p' ∈ (Q ∩ M_R)(𝔸)` and `k' = π(k'')`, where `k'' ∈ R(𝔸) ∩ K`. Then
   `k' = v k''` with `v ∈ U_R(𝔸)`. So `m = (p' v) k''` with `p' v ∈ Q(𝔸)`, and the height `H_Q`
   of `G` (for `K`) at `m` is `H_Q(p' v) = H_Q(p')`. This is the height of `M_R` along
   `Q ∩ M_R` for `K_R`. The subgroup `K_R` need not be maximal compact or suitable in Arthur's
   sense. The intersection `K ∩ M_R(𝔸)` is not used here, because it can fail the Iwasawa
   decomposition. An example is `GL_3` over `ℚ`, with `K` the standard maximal compact subgroup
   conjugated at one prime `p` by `1 + p^{-1} E_{13} ∈ N_0(ℚ_p)` and `M_R = GL_2 × GL_1`. The
   module `Langlands.Global.AdelicIntrinsicLeviIwasawaHeight` treats the case where
   `K ∩ M_R(𝔸)` is maximal compact; there it equals `K_R`.
3. *Reduction to `M_R`.* Let `x = n m a k ∈ S^R(T_1, ω)` and write `n = n_R n^R` and
   `a = a^R a_R` as above, with `y = n^R m a^R ∈ M_R(𝔸)^1`. By step 1,
   `Λ^{T,R} φ(x) = Λ^{T,R} φ(y a_R k)`. Representatives of `Q(F) \ R(F)` can be taken in `M_R(F)`,
   since `R(F) = M_R(F) U_R(F)` and `U_R(F) ⊆ Q(F)`; then `Q(F) \ R(F) = (Q ∩ M_R)(F) \ M_R(F)`.
   Take `δ ∈ M_R(F)`. The constant term of `φ` along `Q` at `δ y a_R k` is the constant term
   along `Q ∩ M_R` at `δ y` of the function `φ_{a_R,k} : m' ↦ φ(m' a_R k)`, because
   `U_Q = U_R (U_Q ∩ M_R)` and `φ` is left `U_R(𝔸)`-invariant. The `𝔞_Q^R`-component of
   `H_Q(δ y a_R k)` is that of `H_Q(δ y)`, because `H_Q` is right `K`-invariant and `a_R` is
   central in `M_R` with `H_0(a_R) ∈ 𝔞_R`. Since `τ̂_Q^R` only sees the `𝔞_Q^R`-component,
   `Λ^{T,R} φ(x)` is the value at `y` of Arthur's truncation `Λ^{T^R}` on `M_R` applied to
   `φ_{a_R,k}`. This truncation is taken for the minimal parabolic subgroup `P_0 ∩ M_R`, the
   compact subgroup `K_R` and the projection `T^R` of `T` to `𝔞_0^R`. The sign
   `(−1)^{dim 𝔞_Q^R}` is Arthur's, with the term `Q = R` counted with `+1`. Moreover, `y` lies in
   the Siegel set of `M_R(𝔸)^1` for `K_R` with compact factors `π(Ω_N)` and `Ω_M`, defined by
   `β(H_0(a^R) − T_1) > 0` for `β ∈ Δ_0^R`.
4. *Dependence on `a_R` and `k`.* `K` is maximal compact, so it is the product of its
   components `K_∞` at the infinite places and `K_f` at the finite places: the product of the
   two projections of `K` is a compact subgroup containing `K`. The form `φ` is
   `K_∞`-finite. It is also right invariant under an open subgroup of `G(𝔸_f)`
   (`IsAdelicSmoothFunction`), which meets `K_f` in a subgroup of finite index. So the right
   translates of `φ` by `K` span a finite-dimensional space `V`. Choose a basis
   `φ_1, …, φ_m` of `V` and points `x_1, …, x_m` with `det(φ_j(x_l)) ≠ 0`. Then
   `φ(· k) = ∑_j c_j(k) φ_j`, where the coefficients `c_j(k)` are fixed linear combinations of
   the values `φ(x_l k)`. They are continuous on the compact group `K`, hence bounded. By
   `𝔷`-finiteness, each `φ_j(m' a_R)` (`m' ∈ M_R(𝔸)^1`, `a_R ∈ A_R(ℝ)^0`) is a finite sum
   `∑_i e^{⟨λ_{ij}, H_R(a_R)⟩} Q_{ij}(H_R(a_R)) ψ_{ij}(m')`, with polynomials `Q_{ij}` and
   automorphic forms `ψ_{ij}` on `M_R(F) \ M_R(𝔸)^1`. Lapid writes constant terms `φ_P` in this
   way and reduces integrals of `Λ^{T,P} φ` to integrals of the truncations `Λ^{T,M} ψ_i(m k)`
   on the Levi subgroup (Lapid 2011, p.318). The truncation on `M_R` is linear, and at a point of
   `M_R(𝔸)^1` it only uses values of its argument on `M_R(𝔸)^1`. Hence
   `Λ^{T,R} φ(x) = ∑_{i,j} c_j(k) e^{⟨λ_{ij}, H_R(a_R)⟩} Q_{ij}(H_R(a_R)) Λ^{T^R} ψ_{ij}(y)`.
   This is a finite sum with the same functions `ψ_{ij}` for all `x` in the Siegel set.
5. *Decay.* For each `ψ_{ij}` and every `N`, Proposition 13.2(a) for `M_R` and `K_R` gives a
   bound `C_N ‖y‖^{−N}` for `Λ^{T^R} ψ_{ij}(y)` on the Siegel set of `M_R(𝔸)^1`. The bound holds
   once `β(T) > c_R` for all `β ∈ Δ_0^R`, with a threshold `c_R` that depends only on `M_R`,
   `K_R` and the fixed data. Arthur proves the proposition for his suitable `K` (2005,
   pp.71–73; 1980, Lemma 1.4). The proof inserts the partition (8.1) into the definition of
   `Λ^T`, estimates the resulting alternating sums of constant terms (13.7), and bounds the
   number of contributing cosets by Lemma 5.1 of Arthur 1978. The Library proves Arthur's
   restricted rapid decay, with the threshold chosen before the function, for every connected
   reductive group and every compact subgroup `K` with `P_0(𝔸) K = G(𝔸)`. This is
   `ArthurTruncation.iwasawaTruncationRapidDecay`, in the module
   `Langlands.Global.ArthurIwasawaTruncationRapidDecayProof`. By step 2 this is the case needed
   for `M_R` and `K_R`. There are finitely many `R`, so `c₀ = max_R c_R` is one threshold for all
   of them. By the comparison in "Correspondence with the sources", the bound gives the factor
   `exp(−n ∑_{β ∈ Δ_0^R} β(H_0(x)))`.
6. *Growth.* On the Siegel set the coefficients `c_j(k)` are bounded, and `‖x‖` is bounded
   below by a constant times `e^{ε |H_0(a)|}` for some `ε > 0`, since the compact factors `n`,
   `m`, `k` are bounded. So the factors `e^{⟨λ_{ij}, H_R(a_R)⟩} Q_{ij}(H_R(a_R))` are bounded
   by a fixed power `‖x‖^r`. The power `r` is determined by the exponents `λ_{ij}` and the
   degrees of the `Q_{ij}`, independently of `n`.

## Use

The statement controls integrals of relatively truncated forms over quotients such as
`R(F) \ M_Q(𝔸)^1` (`R ⊆ Q`) and `Q(F) \ G(𝔸)^1`. Examples are the convergence of the integrals in
the projection property of `Λ^{T,Q}` on `M_Q(F) \ M_Q(𝔸)^1` (the companion statement
`RelativeTruncationProjectionPairingStatement`), the absolute convergence of Lapid's integrals
`I_P(φ, ψ, χ_C, T, ω)` of products `Λ^{T,Q} φ · conj(Λ^{T,Q} ψ)` over `Q(F) \ G(𝔸)^1` (§5.2,
p.320), and the integrability of the terms that appear when a truncation `Λ^{T+X,Q}` is written
through the relative truncations `Λ^{T,R}`, `R ⊆ Q`, as in proofs of Lapid's formula (11)
(p.321).

## Scope

The statement concerns the canonical family `ofMaximalSplitTorus`, its standard parabolic
subgroups, automorphic forms in the sense of `IsAutomorphicOn`, and Siegel sets with the compact
subgroup `K`. It says nothing about derivatives of `Λ^{T,R} φ`, about `T` outside the translated
chamber, or about the dependence of the constants on `T` and on `φ`. Nothing is proved here.
