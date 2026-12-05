# The Borel constant term and the global intertwining integrals on a cover

The module `Langlands.Covering.GenuineBorelConstantTerm` defines, for a group over
`GL_r(𝔸_K)`, the constant term of a function along the unipotent radical `N` of the upper
triangular Borel subgroup, the lift of `N(𝔸_K)` in matrix coordinates, and the intertwining
integrals `I_w f(g) = ∫_{N_w(𝔸_K)} f(w⁻¹ n g) dn` indexed by the permutations `w` of
`{0, …, r - 1}`. These are the two sides of the constant-term formula of Kazhdan and Patterson
(Proposition II.1.2). All declarations are in the namespace
`Langlands.Covering.GenuineAutomorphic`.

## Setting

`K` is a number field and `r` a natural number. `E` is a topological group with homomorphisms
`p : E →* AdelicGL K r` and `s : RationalGL K r →* E`, and `U : UnipotentLiftFamily p s` (of
`Langlands.Covering.GenuineConstantTerms`) gives, for every shape `a + b = r`, a continuous
homomorphism `U.lift h` from the adelic unipotent radical `AdelicBlockUnipotent K a b` of the
standard maximal block parabolic subgroup of shape `(a, b)` to `E`, lifting it through `p` and
agreeing with `s` on rational matrices. Positions in `r × r` matrices are counted from `0`.

The definitions accept every lift family. Some explanations below assume that the block lifts
are **compatible**: there is a continuous homomorphism `ũ : N(𝔸_K) → E`, `N` the upper
unitriangular group, with `p ∘ ũ` the inclusion of `N(𝔸_K)` into `GL_r(𝔸_K)`, whose restriction to
each block radical is `U.lift`. Such a `ũ` then agrees with `s` on `N(K)`, since `U.lift` agrees
with `s` on rational block matrices and these generate `N(K)`.

For the covers of Kazhdan and Patterson the block lifts are compatible. Mœglin and Waldspurger
(I.1.3 (3)) show that for a cover of `G(𝔸)` with finite central kernel, the adelic points `U(𝔸)` of
the unipotent radical of every parabolic subgroup defined over `k` lift canonically into the
cover. The kernel of these covers is central and killed by `n`. For each block radical, two lifts
through `p` of its inclusion agree (`IsUnipotentLift.unique` and `UnipotentLiftFamily.lift_eq` in
`Langlands.Covering.GenuineConstantTerms`): the block radical is isomorphic to an additive group
of adelic matrices, which is divisible, and the difference of the two lifts is a homomorphism from
it into the central kernel, which is killed by `n`, so it is trivial. This uses divisibility; for
other groups of adelic matrices two lifts can differ. For instance, on a rational diagonal
subgroup of a double cover, the rational splitting and its product with a nontrivial homomorphism
into the central kernel `{±1}` are two lifts of the same inclusion. Hence the canonical lift of
`N(𝔸_K)` restricts to `U.lift` on each block radical. The column product
`borelUnipotentLift` below describes the canonical lift under these hypotheses, which is
continuous.

Without compatibility the explanations can fail. For example, take `r = 3`, `E = GL₃(𝔸_K) × T`
for the compact group `T = 𝔸_K / K`, `p` the first projection and `s` with trivial second
component. Give the lift of the radical of shape `(1, 2)` the second component `[x₀₂]`, the class
of the entry at `(0, 2)`, and all other block lifts the trivial second component. For `φ(g, t) =
χ(t)`, with `χ` a nontrivial continuous character of `T`, the average along `(2, 1)` fixes `φ` and
the average along `(1, 2)` kills it, so `borelConstantTerm U φ = 0`. However, the column product
`ñ = borelUnipotentLift U X` of the next section has trivial second component for every `X`, so
the integral of `φ(ñ e)` over `N(K) \ N(𝔸_K)` along this product is `χ(t) ≠ 0` at `e = (g, t)`.

## The constant term along the Borel subgroup

Here `𝔸_K / K` is assumed compact (`[CompactSpace (AdeleQuotient K)]`), so that the matrices over
it carry the Haar probability measure `Langlands.Global.matrixQuotientHaar K a b`, defined in
`Langlands.Automorphic.ConstantTerm`.

- `blockUnipotentAverage u φ e` is `∫ φ(u(X̃) e) dX` over the matrices `X` of size `a × b` over
  `𝔸_K / K`, for `matrixQuotientHaar K a b`, with the integrand `constantTermIntegrand u φ e` of
  `Langlands.Covering.GenuineConstantTerms`. The lift `X̃ = matrixLift X` (also defined in
  `Langlands.Automorphic.ConstantTerm`) is an entrywise,
  set-theoretic section of the quotient map from adelic matrices: it picks some adelic
  representative of each entry, with no further properties. For `φ` left invariant under the
  image under `u` of the rational matrices, `X ↦ φ(u(X̃) e)` descends from the adelic matrices to
  a well-defined function on the quotient, so it does not depend on the selected representatives.
  When moreover `u` is a continuous homomorphic lift through a continuous projection (as `U.lift h`
  through `p` for a topological cover), `u` is a homeomorphism onto its image, with inverse induced
  by the projection, so it induces a homeomorphism of `N_{a,b}(K) \ N_{a,b}(𝔸_K)` onto the quotient
  `u(N_{a,b}(K)) \ u(N_{a,b}(𝔸_K))` of the images, and the average is the integral over `u(N_{a,b}(K)) \ u(N_{a,b}(𝔸_K))` for the
  Haar probability measure transported from the matrix quotient. The definition takes any group
  homomorphism `u`, and for a discontinuous `u` invariance alone does not give such an integral
  (see the example below). If `φ` is continuous, `u` is continuous and multiplication on `E` is continuous, as for the
  continuous block lifts `U.lift h` in the topological group `E` of the setting, then the
  descended integrand is continuous on the compact quotient, so no measurable section is needed.
  For a discontinuous `u` this can fail: over `K = ℚ`, take `E = GL₂(𝔸_ℚ) × ℝ`, a nonzero
  `ℚ`-linear map `L : ℝ → ℝ` vanishing on `ℚ`, `u(x) = (1 + x e₀₁, L(x_∞))` and `φ(g, t) = t`.
  Then `φ` is continuous and invariant under the image of the rational matrices, but at the
  identity the descended integrand is the nonzero homomorphism `[x] ↦ L(x_∞)` from the compact
  group `𝔸_ℚ / ℚ` to `ℝ`, which is not continuous. For the same `u` and `φ ≡ 1` the average is
  `1`. The second projection is trivial on `u(ℚ)` and induces a continuous homomorphism from
  `u(ℚ) \ u(𝔸_ℚ)` to `ℝ`, with a nonzero value `t = L(x_∞)` at the class of `u(x)`. An invariant
  probability measure on `u(ℚ) \ u(𝔸_ℚ)` would push forward to a probability measure on `ℝ`
  invariant under translation by `t`, and there is none, since the translates of `[0, |t|)` by
  the multiples of `t` partition `ℝ` into sets of equal measure. So the quotient of the images has
  no invariant probability measure, and the average is not an integral over it. Unlike `constantTerm`
  of that module, which is a linear map on continuous invariant functions, the average is defined
  for every function `φ : E → ℂ`, so that it can be iterated.
- `borelConstantTerm U φ` applies `blockUnipotentAverage (U.lift h)` for the shapes
  `(r - k, k)`, `k = 0, 1, …, r - 1` in this order, starting from `φ` (a left fold over
  `List.finRange r`). The shape `(r, 0)` has the trivial radical, so its step does not change
  the function. The radical of shape `(r - k, k)` consists of the entries in rows `< r - k` of
  the last `k` columns.

  This explains the construction in this module. Suppose that `E` is a topological group, as in
  the setting, that the block lifts are compatible, with the lift `ũ` of `N(𝔸_K)` (see the
  setting), and that `φ` is continuous and left invariant
  under `s(N(K))`. Each step is then again left invariant under `s(N(K))`, because conjugation by
  `N(K)` preserves each radical and the probability measure on its quotient. After the step for
  `(r - k, k)` the function is left invariant under `ũ` of the entries of `N(𝔸_K)` above the
  diagonal in the last `k` columns. So the step for `(r - k - 1, k + 1)` integrates in effect only
  over the entries of column `r - k - 1` above the diagonal. As column `r - 1` spans a normal
  subgroup of `N` and the remaining columns form the unipotent radical of the Borel subgroup of
  `GL_{r-1}`, induction on `r` and Fubini's theorem identify `borelConstantTerm U φ e` with
  `∫_{N(K) \ N(𝔸_K)} φ(ũ(n) e) dn` for the Haar probability measure on `N(K) \ N(𝔸_K)`. The
  rank-three example in the setting shows why compatibility is needed for this identification.

  The iterated form needs only the block averages, whose integrands descend to the compact
  matrix quotients under the invariance above. It avoids choosing a section of
  `N(𝔸_K) → N(K) \ N(𝔸_K)`.

## The lift of the upper unitriangular group

- `borelColumnBlock X j` is the `j × (r - j)` matrix whose first column is the part
  `(X i j)_{i < j}` of column `j` of `X` above the diagonal and whose other columns vanish. Under
  `blockUnipotent` for the shape `(j, r - j)` it gives the unipotent matrix `1 + y_j e_jᵀ`, where
  `y_j` is that part of column `j` and `e_j` the `j`-th standard basis vector.
- `borelColumnLift U X j` is the image of `borelColumnBlock X j` under `U.lift` for the shape
  `(j, r - j)`.
- `borelUnipotentLift U X` is the product `c_{r-1} ⋯ c_1 c_0` of the column lifts
  `c_j = borelColumnLift U X j`, in decreasing order of `j`. In `GL_r(𝔸_K)` the corresponding
  product `(1 + y_{r-1} e_{r-1}ᵀ) ⋯ (1 + y_0 e_0ᵀ)` is `1 + X⁺`, with `X⁺` the strictly upper
  triangular part of `X`, because `e_kᵀ y_j = 0` for `j < k` kills every cross term. So `p` maps
  `borelUnipotentLift U X` to `1 + X⁺` (this is not proved in the module). When the block lifts
  are compatible, with the lift `ũ` of `N(𝔸_K)`, it is `ũ(1 + X⁺)`, the product of the values of
  `ũ` on the column matrices.

## Measures and the intertwining integrals

- `IsCovolumeOneAdeleHaar μ`, for a measure `μ` on the Borel σ-algebra of `𝔸_K`: `μ` is an
  additive Haar measure and some fundamental domain `F` of the principal adeles
  `principalAdeles K` (for their action by translation) has `μ F = 1`. Since all fundamental
  domains of a discrete subgroup have the same measure and Haar measures differ by positive
  scalars, there is at most one such `μ`. Kazhdan and Patterson normalize the Haar measure on
  `𝔸_K` to be self-dual for a character trivial on `K`, and note that then the volume of `𝔸_K / K`
  is one (citing Weil, *Basic Number Theory*, Ch. VII, §2, Cor. 2 to Thm. 1), so their measure
  satisfies `IsCovolumeOneAdeleHaar`.
- The coordinates of `N_w` are indexed by `permutationInversions r w⁻¹` of
  `Langlands.Group.GL.UpperBruhatFiltration`. For a permutation `v` of `Fin r`,
  `permutationInversions r v` is the finite set of pairs `(i, j)` with `i < j` and `v j < v i`.
  So `permutationInversions r w⁻¹` consists of the positions `(i, j)` with `i < j` and
  `w⁻¹ j < w⁻¹ i`. Let `P_w = GroupScheme.GeneralLinear.permGL K w` be the permutation matrix
  sending `e_b` to `e_{w b}`. Conjugation by `P_w` sends the elementary matrix at `(a, b)` to the
  one at `(w a, w b)`, so these positions are the entries of the group `N_w = N ∩ P_w N⁻ P_w⁻¹`,
  with `N⁻` the lower unitriangular group. In terms of roots, `(i, j)` is the positive root
  `α = e_i − e_j`, and the condition is `w⁻¹ α < 0`.
- `weylInversionMatrix w Y` is the `r × r` matrix with the entries `Y` at the positions
  `permutationInversions r w⁻¹` and zero elsewhere, so `1 + weylInversionMatrix w Y` runs over
  `N_w(𝔸_K)`.
- `borelIntertwiningIntegrand U w f g Y` is `f(s(P_w)⁻¹ ñ(Y) g)`, with
  `ñ(Y) = borelUnipotentLift U (weylInversionMatrix w Y)`.
- `borelIntertwiningIntegral U μ w f g`, for any measure `μ` on the Borel σ-algebra of `𝔸_K`, is
  the Bochner integral of this integrand over the coordinates
  `Y : permutationInversions r w⁻¹ → 𝔸_K` for the product `Measure.pi` of copies of `μ`. It is
  the integral when the integrand is integrable, and `0` otherwise (Mathlib's convention for
  Bochner integrals). When `μ` is an additive Haar measure, the product measure is a Haar measure
  of `N_w(𝔸_K)`. In these coordinates a left or right translation of `N_w(𝔸_K)` adds to the entry
  at `(i, j)` a function of the entries at positions `(i', j')` with `j' - i' < j - i`, so by
  Fubini's theorem and the translation invariance of `μ` it preserves the product measure. This
  holds for every additive Haar measure `μ`.

  For every lift family, `borelIntertwiningIntegral` is the coordinate integral along the chosen
  column section `Y ↦ borelUnipotentLift U (weylInversionMatrix w Y)`, which lies over
  `1 + weylInversionMatrix w Y`. The Haar property of the coordinate measure concerns the base
  group `N_w(𝔸_K)` and does not make this section agree with a lift of `N_w(𝔸_K)` as a group. The
  comparison with the operator of Kazhdan and Patterson,
  `I_w f(g) = ∫_{N_w(𝔸_K)} f(w⁻¹ ñ g) dn` with `ñ` the canonically lifted element of `N_w(𝔸_K)`,
  uses the following hypotheses. The block lifts are compatible, so that the column section is
  the canonical homomorphic lift `ũ` of `N(𝔸_K)` restricted to `N_w(𝔸_K)`, as for the
  Kazhdan–Patterson covers (see the setting). The rational element `s(P_w)` comes from the
  splitting `s` of `GL_r(K)`. The measure `μ` satisfies `IsCovolumeOneAdeleHaar`, the
  normalization of Kazhdan and Patterson. The section `f` is a principal series section for which
  the integrand is integrable. Under these hypotheses `borelIntertwiningIntegral U μ w f g` is
  `I_w f(g)`; for `μ` the self-dual measure the product measure is the product of self-dual
  measures that Kazhdan and Patterson use. The scale of `μ` matters: replacing `μ` by `c • μ`
  with `c > 0` multiplies the product measure, and hence the integral, by `c` to the number of
  inversion coordinates of `w`. For the identity permutation there are no coordinates, the product
  measure is the unit mass on the single point, and the value `f(g)` does not depend on the scale.

  Without compatibility the two integrals can differ even for covolume-one `μ`. Take `r = 3`,
  `E = GL₃(𝔸_K) × (𝔸_K / K)`, `p` the first projection and `s` with trivial second component.
  Give the lift of the radical of shape `(2, 1)` the second component `[x₀₂]` and the other block
  lifts the trivial second component. The column section then has second component `[x₀₂]`. It
  sends `1 + e₀₁` and `1 + b e₁₂` to elements with second component zero, while their product
  goes to an element with second component `[b]`, so it is not a homomorphism. For the longest
  permutation `w`, `N_w = N`, and for `f` the product of a nontrivial character of the second
  factor and a compactly supported bump function on `GL₃(𝔸_K)`, the integrals along the column
  section and along the product splitting `x ↦ (x, 0)` differ when the bump has positive
  integral and its restriction to the integration cell is supported where the real part of the
  character at `[x₀₂]` is less than one: the second integral is the integral of the bump, and the
  real part of the first is smaller.

The integrals `I_w f` of a principal series section `f` arise in the constant term of its
Eisenstein series through the Bruhat decomposition `GL_r(K) = ⊔_w B(K) P_w⁻¹ N_w(K)`, `B` the
upper triangular Borel subgroup. The factorization of `I_w` into local intertwining operators is
not formalized.

## Sources and provenance

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), registered
source `kazhdan-patterson-1984-metaplectic-forms`,
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770), §II.1:

- printed p. 109 (PDF p. 76): the additive Haar measure on `𝔸_K` is self-dual for a character
  trivial on `K`, with `meas(𝔸_K / K) = 1`, and it is a product of local self-dual measures;
- top of printed p. 110 (PDF p. 77): the measures on the other adelic groups are Tamagawa
  measures, which give `N₊(K) \ N₊(𝔸)` volume one;
- printed p. 110 (PDF p. 77): Proposition II.1.2, the constant term
  `∫_{N₊(K) \ N₊(𝔸)} E(ng, ω, f₀) dn = ∑_{w ∈ W} I_w(f₀)(g)` with
  `I_w(f₀)(g) = ∫_{N_w} f₀(w⁻¹ n g) dn`, and its proof through the Bruhat decomposition, where
  `N₊(w)` corresponds to the positive roots `α` with `w⁻¹ α < 0`.

C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
University Press, 1995, chapter collection registered as
`moeglin-waldspurger-1995-spectral-decomposition`: I.1.3 (3), printed p. 4 (PDF p. 4 of the
chapter file `05.1_pp_1_18_Hypotheses_and_general_notation.pdf`, registered as
`moeglin-waldspurger-1995-hypotheses-notation`,
[DOI 10.1017/CBO9780511470905.003](https://doi.org/10.1017/CBO9780511470905.003)), the canonical
lift of `U(𝔸)` into a cover with finite central kernel, for the unipotent radical `U` of a
parabolic subgroup defined over `k`.

The module is derived: it makes the integrals of the source definite for an arbitrary group over
`GL_r(𝔸_K)` with a family of unipotent lifts, over a number field `K`. Kazhdan and Patterson
(§II.1, p. 107) work over a global field; the global function-field case is outside this module,
whose adelic interface requires `[NumberField K]`, and the Kazhdan–Patterson ledger
`notes/covering/kazhdan-patterson-local-ledger.md` records this scope. The iterated form of the constant term, the column
product for the lift of `N(𝔸_K)`, the coordinates on `N_w` and the characterization of the Haar
measure by the volume of `𝔸_K / K` are choices of the formalization, explained above. The
examples of incompatible block lifts and of a discontinuous block homomorphism are derived. PDF page numbers count from one.
