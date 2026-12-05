# Constant terms of `L²([GL_n])` detected by the unfolded pairings of cuspidal data

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedDetectionStatement` works in
the namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It states the proposition
`GeneralLinearCuspidalDatumUnfoldedDetectionStatement` and does not prove it.

## Statement

Let `F` be a number field whose additive adele quotient is compact, `r : ℕ`, and `y` a vector of
canonical `L²([GL_{r+1}])` (`Lp ℂ 2` of `RestrictionSplitCentre.canonicalMeasure`). Let
`d : Fin k → ℕ` with `hd : ∑ j, (d j + 1) = r + 1`, and let `P` be a proper rational parabolic of
`GL_{r+1}` whose subgroup functor is the block parabolic
`blockParabolic (standardBlockWeight (cuspidalDatumShape d hd).cuts)` of the shape with blocks of
sizes `d j + 1`. Suppose that

1. `HasVanishingStandardBlockL2ConstantTerm F r y B'` holds for every ordered block shape `B'` of
   `r + 1` whose cut set strictly contains that of `cuspidalDatumShape d hd`. These are the
   standard block parabolics strictly contained in `P`.
2. For every family `S j : CuspidalOperatorRealization F (d j)` with each `S j` trivial on the
   positive split centre of its block (`CuspidalPairPoles.IsTrivialOnSplitCentre`), every section
   `φ` of the datum (`IsCuspidalDatumSection d hd S φ`) and every smooth (`ContDiff ℝ ⊤`)
   compactly supported profile `h₀ : (Fin k → ℝ) → ℂ`, the function
   `cuspidalDatumUnfoldedIntegrand d hd P y φ h₀` is integrable, for the Haar measure of the
   norm-one adelic group `G¹`, on the fundamental domain `LeftCosetSpace.fundamentalDomain` of the
   rational points `generalLinearParabolicRationalNormOne F r P` of `P`, and its integral over
   that fundamental domain is `0`.

Then the constant term of `y` along `P`, `properParabolicPositivePeriod` of
`(canonicalL2Equiv F _).symm y` with the canonical split component, vanishes almost everywhere
for the Haar measure of `G¹`.

The integrand is `conj(h₀(proj H(g)) φ(g)) · y_P(g)`, with `y_P` that constant term. It is defined
in the module `Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedPairing`. For `k = 1`
there is no such `P`, and the statement is vacuous.

## Relation to the literature

C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
University Press, 1995 (`moeglin-waldspurger-1995-spectral-decomposition`):

- II.1.12, pp. 99–100 (file `06.1_pp_78_100_Definitions.pdf`, PDF pp. 22–23), proof of the
  Theorem: once the scalar products with the pseudo-Eisenstein series are unfolded, letting `φ`
  vary in the Paley–Wiener space of a cuspidal datum `(M, 𝔓)` shows that the cuspidal part of the
  constant term `f_P` is zero.
- I.3.4, pp. 45–47 (file `05.3_pp_40_48_Cuspidal_components.pdf`), Proposition and Remark 2:
  cuspidal components along all standard parabolic subgroups determine a function, or an `L²`
  function. The proof uses that the cuspidal components of `f` and of `f_P` along a standard
  `P' ⊆ P` coincide.

J. Arthur, *Eisenstein series and the trace formula*, Corvallis 1977, Part 1, Proc. Sympos. Pure
Math. 33 (1979) (`arthur-1979-eisenstein-series-trace-formula`), p. 257 (PDF p. 250), Lemma 6: the
orthogonal decomposition of `L²` along cuspidal data.

The proposition is the part of the induction step of this argument that follows the unfolding,
for the standard block parabolic `P = MU` of `G = GL_{r+1}`. Hypothesis 2 is the unfolded form of
orthogonality to the pseudo-Eisenstein packets of the datum. The module
`Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingStatement` states the unfolding
identity that connects the two. The proposition is a derived statement. The following steps
explain why it holds; this module proves none of them.

Write `A_G` for the positive split centre of `G(𝔸)`. The canonical `L²` space consists of
functions on `[G] = A_G G(F) \ G(𝔸)`, which is identified with `G(F) \ G¹`. Write `K` for
the standard maximal compact subgroup, `ρ` for right convolution, `h*(x) = conj(h(x⁻¹))`, and
`𝔞 ⊂ ℝ^k` for the hyperplane of coordinate sum zero. It is the image of the projection
`proj = cuspidalDatumCentreProjection d`.

1. Smoothing. An `L²` vector need not have moderate growth, and its constant term `y_P` is only
   a locally integrable function, defined almost everywhere. As in the proof of I.3.4, one first
   convolves on the right by a smooth compactly supported function `h` on `G(𝔸)` that is
   `K`-finite on both sides. I.2.5, Lemma (b) (p. 27, file
   `05.2_pp_18_40_Automorphic_forms_growth_constant_terms.pdf`, PDF p. 10), states that `ρ(h) y`
   and its derivatives have uniformly moderate growth in the sense of I.2.3 (p. 25, PDF p. 8):
   one exponent `r` with `|δ(X) ρ(h) y(g)| ≤ c_X ‖g‖^r` for every `X` of the enveloping algebra.
   It is stated for `y` in `L²(G(k) \ G)_ξ`, the space with a fixed unitary character `ξ` of the
   full adelic centre. The printed proof displays, for part (a), `ρ(h) φ(x)` as an integral of
   `φ` against the periodized kernel `g ↦ ∑_{γ ∈ G(k)} h(x⁻¹ γ g)` and invokes I.2.4,
   Lemma (b)(i) (pp. 25–26, PDF pp. 8–9). It treats the derivatives through the left action of
   the Lie algebra on `h`, and states that the proof of (b) is analogous.
   The canonical `L²` space has no fixed central character. For it the estimate is proved in the
   module `Langlands.Global.AdelicCanonicalL2Smoothing`. Write `Γ = A_G G(F)` and `μ_Γ` for its
   Haar measure. For a continuous compactly supported `h`, `exists_canonicalConvolutionKernel`
   writes `ρ(h) y(x) = ⟨w_x, y⟩` with kernel vectors `w_x` in canonical `L²`. These satisfy
   `‖w_x‖² ≤ ‖h‖_∞ ‖h‖_{L¹} μ_Γ(Γ ∩ x S x⁻¹)` with `S = supp h · (supp h)⁻¹`. By
   `RestrictionSplitCentre.canonicalSubgroupConjugateGrowth` there is an exponent `d` such that
   every compact `S` has a constant `B` with `μ_Γ(Γ ∩ x S x⁻¹) ≤ B ‖x‖^d` for all
   `x ∈ G(𝔸)`. Here `‖x‖` is the adelic height of a faithful matrix representation
   (`RepresentationGrowth.adelicHeight`). The exponent `d` is chosen before the compact set. This
   bound on `Γ` plays the role of the count in the proof of I.2.4, Lemma (a)(i), which bounds
   the number of `γ ∈ G(k)` in `x C C⁻¹ x⁻¹`. By the Cauchy–Schwarz inequality,
   `RestrictionSplitCentre.exists_canonicalL2Smoothing_bound` gives
   `|ρ(h) y(x)| ≤ C ‖x‖^m ‖y‖` for every `y` and every `x`. Its proof takes the exponent `m` to be
   `d`, which does not depend on `h`, and `hasModerateGrowthFunction_canonicalL2Smoothing`
   deduces moderate growth. An archimedean derivative of `ρ(h) y` is `ρ(h') y`, where `h'` is a
   derivative of `h` under left translation. It is again smooth, with support in that of `h`, so
   the same exponent serves `h` and all its left derivatives. Hence `ρ(h) y` and its derivatives
   have uniformly moderate growth. Moreover `ρ(h) y` is smooth, left invariant under `A_G G(F)`,
   and right `K`-finite because `h` is left `K`-finite. By Fubini's theorem, constant terms
   commute with right convolution: `(ρ(h) y)_Q = ρ(h)(y_Q)` almost everywhere for every standard
   `Q`. Hence hypothesis 1 holds for `ρ(h) y`.
   Conversely, suppose that `(ρ(h) y)_P = 0` for all such `h`. Every smooth compactly supported
   function is a uniform limit of finite sums of its bi-`K`-finite parts, with supports in a fixed
   compact set: at the archimedean places this is the convergence of Fourier series of smooth
   functions on `K_∞ × K_∞`, and at the finite places finitely many `K`-types occur. So
   `ρ(h)(y_P) = 0` for every smooth compactly supported `h`. As `y_P` is locally integrable, an
   approximate identity gives `y_P = 0` almost everywhere.
2. The tests in the compact picture. For a section `φ` put
   `Φ_φ(κ)(m) = δ_P(m)^{-1/2} φ(m κ)`, for `κ ∈ K` and `m ∈ M(𝔸)`. The section predicate makes
   `κ ↦ Φ_φ(κ)` smooth and right `K`-finite. Its values lie in the span of the products of forms
   of the `S j`, which are invariant under the positive split centre of `M`, the product of those
   of the blocks. For `b ∈ P(𝔸) ∩ K` with Levi component `m_b`, the left `U(𝔸)`-invariance of `φ`
   gives the equivariance `Φ_φ(bκ)(m) = Φ_φ(κ)(m m_b)`. So the tests are `K`-finite vectors of
   the representation of `K` induced from `P(𝔸) ∩ K`, the compact picture of Mœglin–Waldspurger
   II.1.1 (pp. 78–79, PDF pp. 1–2). They are not arbitrary `K`-finite maps on `K`. Conversely,
   every `K`-finite vector `Φ` of this induced representation with values in that span is `Φ_φ`
   for the section `φ(u m κ) = δ_P(m)^{1/2} Φ(κ)(m)` of the same data. For a finite set `T` of
   `K`-types, these vectors with `K`-types in `T` form a finite-dimensional space `V_T`. Indeed,
   by Frobenius reciprocity the multiplicity of a `K`-type is the dimension of a space of
   `(P(𝔸) ∩ K)`-equivariant maps from it into the span of the products. That dimension is finite
   because the cuspidal representations of the blocks are admissible.
3. The tests under convolution. Hypothesis 2 passes to `y' = ρ(h) y`. By the unfolding identity
   of `GeneralLinearCuspidalDatumPacketUnfoldingStatement`, hypothesis 2 says that `y` is
   orthogonal to the classes `θ` of the pseudo-Eisenstein packets of the data. Applied to `y'`,
   the same identity supplies the integrability that hypothesis 2 requires for `y'`. Since `θ`
   is a sum of left translates of `h₀(proj H) φ`, `ρ(h*) θ` is the packet of
   `ρ(h*)(h₀(proj H) φ)`, and `⟨θ, ρ(h) y⟩ = ⟨ρ(h*) θ, y⟩`. So it suffices to show that
   `ρ(h*)(h₀(proj H) φ)` is a finite sum of functions `h₀'(proj H) φ'`, with sections `φ'` of the
   same data and smooth compactly supported profiles `h₀'`.
   Only the restriction of `h₀` to `𝔞` matters; let it vanish outside the ball of radius `R₀`.
   Its Fourier–Laplace transform `ĥ(λ) = ∫_𝔞 h₀(X) e^{−⟨λ, X⟩} dX`, for `λ ∈ 𝔞*_ℂ`, is entire.
   The Paley–Wiener space of II.1.4 (p. 84, file `06.1_pp_78_100_Definitions.pdf`, PDF p. 7)
   consists of the entire functions `f` for which some `r > 0` gives
   `sup_λ |f(λ)| e^{−r ‖Re λ‖} (1 + ‖λ‖)^n < ∞` for every `n`. The polynomial factor uses the
   full norm of `λ`. The transform `ĥ` satisfies these bounds with `r = R₀`. Fix an orthonormal
   basis of `𝔞`, write `λ_j` for the coordinates of `λ` and `∂_j` for the partial derivatives of
   the restriction of `h₀` to `𝔞`. Since `∂_j e^{−⟨λ, X⟩} = −λ_j e^{−⟨λ, X⟩}`, integration by
   parts gives `λ_j^n ĥ(λ) = ∫_𝔞 (∂_j^n h₀)(X) e^{−⟨λ, X⟩} dX`. As
   `|e^{−⟨λ, X⟩}| ≤ e^{R₀ ‖Re λ‖}` for `‖X‖ ≤ R₀`, this yields
   `|λ_j|^n |ĥ(λ)| ≤ ‖∂_j^n h₀‖_{L¹(𝔞)} e^{R₀ ‖Re λ‖}`. For a coordinate `j` with maximal
   `|λ_j|`, `‖λ‖ ≤ (dim 𝔞)^{1/2} |λ_j|`. Together with the bound `‖h₀‖_{L¹(𝔞)} e^{R₀ ‖Re λ‖}` for
   `n = 0`, this gives `|ĥ(λ)| ≤ C_n e^{R₀ ‖Re λ‖} (1 + ‖λ‖)^{−n}` for every `n`. Conversely, by
   the Paley–Wiener theorem, an entire function with these bounds for some `r` in place of `R₀`
   is the transform of a smooth function on `𝔞` that vanishes outside the ball of radius `r`.
   By Fourier inversion, `h₀(proj H(g)) φ(g)` is, up to a constant fixed by the measures, the
   integral over `λ ∈ i𝔞*` of `ĥ(λ) φ_λ(g)`, with `φ_λ(g) = e^{⟨λ, proj H(g)⟩} φ(g)`. This is
   the Fourier transform of II.1.3 (pp. 81–84, PDF pp. 4–7).
   Since `proj H(m g) = proj H(m) + proj H(g)` for `m ∈ M(𝔸)`, `φ_λ` lies in the representation
   induced from the data twisted by `λ`, normalized by `δ_P^{1/2}` as in II.1.1. Its compact
   picture `κ ↦ (m ↦ δ_P(m)^{-1/2} e^{−⟨λ, proj H(m)⟩} φ_λ(m κ))` is `Φ_φ`. The compact
   picture of the right translate of `φ_λ` by `x ∈ G(𝔸)` is `κ ↦ e^{⟨λ, proj H(κ x)⟩} Ψ_x(κ)`,
   where `Ψ_x` is the compact picture of the right translate of `φ` by `x`. Consider the norm
   `(∫_K ‖Φ(κ)‖² dκ)^{1/2}`, with `‖Φ(κ)‖` the norm in `L²(M(F) \ M(𝔸)¹)`. For it the normalized
   induced representation at `λ = 0` is unitary, so `‖Ψ_x‖ = ‖Φ_φ‖`. Choose `R` with
   `‖proj H(κ x)‖ ≤ R` for all `κ ∈ K` and all `x` in the compact support of `h*`. Then the
   compact picture of `ρ(h*) φ_λ` has norm at most `‖h*‖_{L¹} ‖Φ_φ‖ e^{R ‖Re λ‖}`, uniformly in
   `Im λ`.
   The right `K`-translates of `ρ(h*) φ_λ` are the vectors `ρ(h'') φ_λ` with `h''` a left
   `K`-translate of `h*`. So its `K`-types lie in the finite set `T` of the left `K`-types of
   `h*`, and its compact picture lies in `V_T`. Let `Φ_1, …, Φ_N` be an orthonormal basis of `V_T`,
   the compact pictures of sections `φ_1, …, φ_N` of the data. The compact picture of
   `ρ(h*) φ_λ` is then `∑_i M_i(λ) Φ_i`. Each coefficient `M_i(λ)` is entire in `λ` because `h*`
   has compact support, and `|M_i(λ)| ≤ ‖h*‖_{L¹} ‖Φ_φ‖ e^{R ‖Re λ‖}`. Multiplying by the bound
   on `ĥ`, the entire function `ĥ M_i` satisfies
   `|ĥ(λ) M_i(λ)| ≤ C_n ‖h*‖_{L¹} ‖Φ_φ‖ e^{(R₀ + R) ‖Re λ‖} (1 + ‖λ‖)^{−n}` for every `n`.
   These are the bounds of II.1.4 with `r = R₀ + R`. By the Paley–Wiener theorem `ĥ M_i` is the
   transform of a smooth function `h_i` on `𝔞` vanishing outside the ball of radius `R₀ + R`.
   Exchanging the convolution with the Fourier integral, which converges absolutely, gives
   `ρ(h*)(h₀(proj H) φ) = ∑_i h_i(proj H) φ_i`. Finally `h_i(proj H) = h₀'(proj H)` for the
   smooth compactly supported function `h₀'(x) = h_i(proj x) χ(x − proj x)` on `ℝ^k`, where `χ`
   is a smooth compactly supported function on the central line `ker proj` with `χ(0) = 1`.
   Write `y' = ρ(h) y` from now on.
4. Cuspidal slices. Write `g = u a m κ` with `u ∈ U(𝔸)`, `a` in the positive split part `A_P^G`
   of the centre of `M` modulo that of `GL_{r+1}`, `m ∈ M(𝔸)¹` and `κ ∈ K`. Put
   `Y_{a,κ}(m) = δ_P(a)^{-1/2} y'_P(a m κ)`. Let `Q ⊊ P` be a standard block parabolic. The
   unipotent radical of `Q` is that of `P` times that of `Q ∩ M`, and the mass-one measures of
   the rational quotients are compatible. So the constant term of `y'_P` along `Q ∩ M` is
   `y'_Q = 0`, and each slice `Y_{a,κ}` has vanishing constant terms along all proper standard
   parabolics of `M`. These slices are smooth, `K`-finite and of uniformly moderate growth. By
   I.2.12, Corollary (p. 35, file `05.2_pp_18_40_Automorphic_forms_growth_constant_terms.pdf`,
   PDF p. 18), applied to `M`, they are rapidly decreasing. Hence they lie in the cuspidal part
   of `L²(M(F) \ M(𝔸)¹)` and depend continuously on `(a, κ)`. For `b ∈ P(𝔸) ∩ K` with Levi
   component `m_b`, the left `U(𝔸)`-invariance of `y'_P` gives the equivariance
   `Y_{a,bκ}(m) = Y_{a,κ}(m m_b)` of step 2.
5. The pairing in the compact picture. With the Iwasawa integration formula and the mass-one
   fibres, the unfolded integral for `y'` is a positive multiple of
   `∫ conj(h₀(proj H(a))) ∫_K ⟨Φ_φ(κ), Y_{a,κ}⟩ dκ da`, with the inner product taken in
   `L²(M(F) \ M(𝔸)¹)`. The inner integral is continuous in `a`, and the profiles `h₀` separate
   the heights. So for every `a` the map `κ ↦ Y_{a,κ}` is orthogonal to all the tests `Φ_φ`.
6. Density. The cuspidal part of `L²(M(F) \ M(𝔸)¹)`, with `M = ∏_j GL_{d j + 1}`, is the Hilbert
   sum of irreducible cuspidal representations of `M(𝔸)¹`. Each of them is a completed tensor
   product of irreducible cuspidal representations of the blocks that are trivial on the positive
   split centres of the blocks. Each of these is realized by a `CuspidalOperatorRealization` on
   its smooth `K`-finite vectors. Consider the space of square integrable maps
   `K → L²_cusp(M(F) \ M(𝔸)¹)` with the equivariance of step 2. In it, the `K`-finite maps with
   values in finitely many such products are dense, and they are finite sums of maps `Φ_φ` of
   sections of such data. By steps 4 and 5, `κ ↦ Y_{a,κ}` lies in this space and is orthogonal
   to a dense subspace, so it is zero for every `a`. Thus `(ρ(h) y)_P = 0` for every `h`, and
   `y_P = 0` almost everywhere by step 1.

These steps follow the proof of I.3.4 (pp. 45–46): smoothing, rapid decay of functions whose
constant terms vanish, and density of cusp forms. Remark 2 there (p. 47) extends the criterion to
`L²` functions through the smoothing of I.2.5. In the terms of I.3.4, steps 4–6 show that the
cuspidal component of `y` along `P` vanishes, and that `y_P` coincides with it because the
constant terms along the `Q ⊊ P` vanish. The smoothing is needed because the slices of `y_P`
itself are not controlled by `‖y‖`. The number of `γ ∈ P(F) \ GL_{r+1}(F)` with `H_P(γ g)` in a
fixed compact set can be unbounded in `g`, for example for the parabolic of type `(2, 1)` of
`GL_3`. So the bound `|y_P|² ≤ (|y|²)_P` on the mass-one fibres does not integrate, over a compact
band of heights, to a multiple of `‖y‖²`.

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermReduction` proves that
this proposition and `GeneralLinearCuspidalDatumPacketUnfoldingStatement` together imply
`GeneralLinearCuspidalDatumConstantTermStatement`.
