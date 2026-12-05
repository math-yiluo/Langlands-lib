# Lemma I.8 for square-integrable blocks and Proposition I.9 on segments

Module `Langlands.Representation.NormalizedIntertwining.GenericSegmentInputs`. It states two
results of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989)
(`moeglin-waldspurger-1989-residual-spectrum`, PDF page = printed page − 603). Both are used in
the proof of §I.11 (printed pp. 640–643), which gives `GenericSegmentImageStatement` and
`GenericSegmentDiagramStatement`.

Let `F` be a \(p\)-adic field with its canonical topology. All representations below are
smooth and complex, and square-integrability is modulo the center. Write `π[x]` for the
twist by `|det|^x` and `×` for normalized parabolic induction.

## `SquareIntegrableSegmentDiagramStatement`

Fix a unitary additive character `ψ` of `F` and a Haar measure `ν` self-dual for `ψ`.
Let `π_1, …, π_m` be irreducible unitarizable square-integrable representations, with
`π_i` of `GL_{n_i+1}(F)`. Given `k_i ∈ ℕ`, put `b_i = k_i / 2`, `p_i = k_i + 1`,
`r = ∑ᵢ p_i` and `N = ∑ᵢ p_i(n_i + 1)`. Let `π` be the family with `p_i` consecutive
copies of each `π_i` (`segmentBlocks`), and let `λ(t)` list `(b_i + t_i, …, -b_i + t_i)`
for each `i` (`segmentParameter`), where `t ∈ ℂ^m`. Let `w` reverse the order within each
segment (`segmentReversal`), and write `w_i` for reversal of the `i`th segment alone.

Assume `J_i`, a representation of `GL_{p_i(n_i+1)}(F)`, is isomorphic to the image of
some normalized value `N(w_i, π_i ⊗ ⋯ ⊗ π_i, (b_i, …, -b_i))`. Let `I(J, t)` be
`J_1[t_1] × ⋯ × J_m[t_m]` (`induced` on `segmentBlockShape`). Given `σ, w' ∈ S_r` and
`s ∈ ℂ^m`, put `π' = w'^{-1} π` and `λ'(t) = w'^{-1} λ(t)`. Assume

- (a) `Re(λ'(s)_{j₁} - λ'(s)_{j₂}) > -1` for `j₁ < j₂` among the `r` positions.
- (b) `σ` is increasing on the positions of each segment in `π`.
- (c) `Re(s_i - s_j) > -1` for `i < j`.

There are injective intertwining maps `E(t) : I(J, t) → I(ww'π', ww'λ'(t))`. A single
linear map on the compact charts gives every `E(t)` after restriction to `GL_N(O_F)`.
Wherever `N(w, w'π', w'λ'(t))` has a value, that value and `E(t)` have the same image.

Write `H₁, …, H₅` for the normalized families
`N(w', π', λ'(t))`, `N(w, w'π', w'λ'(t))`, `N(ww', π', λ'(t))`,
`N(σw, w'π', w'λ'(t))` and `N(σww', π', λ'(t))`, respectively. The sixth family is
`N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ E(t)`. In Lean its presentations are rational
families `Q` for which there is a presentation `P₆` of the restricted normalized family
`N(σ, ww'π', ww'λ'(t))` satisfying
`P₆.denAt(t) · (Q.num(t) f)(g) = Q.denAt(t) · (P₆.num(t) (E(t) f))(g)`
for every `t`, `f ∈ I(J, t)` and `g ∈ GL_N(F)`. Holomorphy at a point means there
is a presentation with nonvanishing denominator there, and values are obtained from
all such presentations.

- (i) Wherever all six families are holomorphic, their values `A₁, …, A₅, A_σ`
  satisfy `A₃ = A₂ ∘ A₁` and `A₅ = A₄ ∘ A₁`. If `E(t) h = A₂ f`, then
  `A_σ h = A₄ f`. Lean compares these outputs by evaluation on `GL_N(F)`.
- (ii) All six families are holomorphic at `s`. For every value `A₃` of `H₃` and
  `A_σ` of `N_σ` there, the image of `A₃` is `E(s)(I(J, s))` and `A_σ ≠ 0`.

The diagram is that of Lemma I.8 (i)–(ii) (printed pp. 633–634). A square-integrable
block is the one-factor case of the presentation in §I.11, with `v = 0`. Therefore
`e(J) = 1`, giving the bound in (a) and (c). The regularity of the operators out of
`I(π', λ'(s))` uses (a), as in §I.10 and §I.11. For (P), absorb the imaginary parts of
`s_i` into the unitary twists of `π_i` and consider the segments with endpoints
`a_i = Re(s_i) - b_i` and `d_i = Re(s_i) + b_i`. As in §I.10 (printed pp. 639–640),
if the triples for `i < j` are linked and the `j`th segment dominates the `i`th,
then `a_j ≥ a_i + 1` and `d_j ≥ d_i + 1`. Averaging gives
`Re(s_j - s_i) ≥ 1`, excluded by (c). Thus linked pairs occur in the order required
by (P), the use of (c) cited in §I.11 (printed p. 642).

## `SegmentHeadProductIrreducibleStatement`

Let `δ_1, …, δ_q` be irreducible unitarizable square-integrable representations, `δ_l` of
`GL_{N_l}(F)` (a block shape `C` of `n`). Let `v_l` be real with `|v_l| < 1/2`, let `a ∈ ℝ`,
`k ∈ ℕ` and `b = a + k`. Let `J_l` be an irreducible head (`Classification.IsIrreducibleHead`)
of `δ_l[v_l + b] × ⋯ × δ_l[v_l + a]` (`twistedProductInduced` on the uniform shape with `k + 1`
blocks). The head condition means that `J_l` is irreducible and that a quotient map to
`J_l` exists whose kernel equals that of every irreducible quotient map. Then
`J_1 × ⋯ × J_q` is irreducible. The block shape for this induction is
`scaledShape C (k + 1)`, with sizes `(k + 1)N_l` and total size `(k + 1)n`.

The Proposition of §I.9 (printed p. 638) gives irreducibility of the product of the
`J(δ_l, a_l, b_l)` for pairwise unlinked triples. In the application in §I.11 (printed
p. 642), both endpoint differences between the `l`th and `l'`th segments are
`v_l - v_{l'}`. Since `|v_l - v_{l'}| ≤ |v_l| + |v_{l'}| < 1`, the separation
required for linkage cannot occur. This gives the pairwise hypothesis of §I.9 in the
given block order.
