# Comparison of two realizations of the same-Levi integrals for unramified twists

Let `π` be a representation of the Levi subgroup `M`, `H : M →* Multiplicative (Fin n → ℤ)`,
`q` real, and `π_s = unramifiedTwist π H q s` the twists `π ⊗ q^{-⟨s, H(·)⟩}` for `s ∈ ℂⁿ`.
Let `K` be an open subgroup of `G`. The module proves that a meromorphic family of same-Levi
operators for `π_s`, in the compact picture of `K`, is determined by the same-Levi integrals
it realizes on some nonempty open set of parameters, even when two families realize the
integrals on disjoint open sets:

- `LeviParabolic.eq_of_realizes_of_meromorphic`, for one ordered pair `Q, Q'`: suppose
  `G = Q.P K`, `G = Q'.P K`, `H(m_p) = 1` for `p ∈ Q.P ∩ K`, `π` is smooth, compact open
  subgroups are cofinal in `M`, and the Borel sets of `(N_Q ∩ N_{Q'}) \ N_{Q'}` are
  measurable (`OpensMeasurableSpace`). Let `J₁(s), J₂(s) : I_Q(π_s) → I_{Q'}(π_s)` satisfy
  the meromorphy clause of `SameLeviFamily.MeromorphicOn` for this pair with denominators
  `D₁, D₂` (analytic on `ℂⁿ`, not identically zero), and let `J_i(s)` be given by the
  same-Levi integral for the measure `μ` (`LeviParabolic.Realizes`) for `s` in a nonempty
  open set `C_i`. Then `J₁(s) = J₂(s)` whenever `D₁(s) ≠ 0` and `D₂(s) ≠ 0`.
- `SameLeviFamily.normalizedValue_eq_of_realizesOn`: for a finite set `S` of parabolic
  decompositions with Levi factor `M`, with the hypotheses above for every `Q ∈ S`, if `J₁`
  and `J₂` both satisfy `SameLeviFamily.MeromorphicOn K S` and
  `SameLeviFamily.RealizesOn S` for the measures `μ`, then
  `SameLeviFamily.normalizedValue K S (unramifiedTwist π H q) J₁ r s₀` equals the same expression
  with `J₂` for all normalizing factors `r` and every `s₀`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3: the operators `J_{P'|P}(π_λ)` are
defined by the integrals where these converge and are continued meromorphically, as maps
between spaces that do not depend on `λ` (the compact picture). The results here are the
uniqueness of that continuation, in the Library's model of the compact picture
(`LeviParabolic.Flat`, `SameLeviFamily.MeromorphicOn`) and of the normalized values
(`SameLeviFamily.IsNormalizedValue`, `SameLeviFamily.normalizedValue`).

## Auxiliary results

- `unramifiedCharacter_eq_one_of_eq_one`, `unramifiedTwist_apply_of_eq_one`: where `H(m) = 1`,
  `χ_s(m) = 1` and `π_s(m) = π(m)`.
- `isSmoothVector_dual_unramifiedTwist`: if `H` is trivial on an open subgroup `M₀` of `M`,
  a functional fixed under the contragredient of `π_s` by an open subgroup `L` is fixed under
  the contragredient of `π_t` by `L ∩ M₀`, since `π_t = π_s` on `M₀`. So the smooth duals of
  all the `π_s` have the same elements.
- `isSmooth_unramifiedTwist`: under the same hypothesis, `π_s` is smooth when `π` is; a vector
  fixed by `L` under `π` is fixed by `L ∩ M₀` under `π_s`.
- `Langlands.Endoscopy.Tempered.FiniteLocal.separate`: when compact open subgroups are cofinal, two vectors of a smooth
  representation on which all smooth functionals agree are equal
  (`smoothBidual_injective_of_compact_cofinal`).
- `LeviParabolic.exists_twistedIntegrand`: let `G = Q.P K` with `K` open and `H` trivial on
  the Levi components of `Q.P ∩ K`, let `F` be a family of sections of `I_Q(π_s)` flat for
  `K`, `N'` a subgroup, `k ∈ G`, `ℓ` a functional and `s₀ ∈ ℂⁿ`. Then there are a continuous
  `c` and a function `g` on `WeylQuotient Q.N N' 1 = (N_Q ∩ N') \ N'` such that, for every `s`
  and every function `Φ` on the quotient with `Φ(N_Q y) = F_s(y k)`,
  `ℓ(Φ(x)) = g(x) e^{⟨c(x), s⟩}`. With the height `h` of
  `LeviParabolic.exists_unramifiedHeight` (`h(p g) = H(m_p) h(g)`, `h` right `K`-invariant,
  `h = 1` on `K`), `c` is the descent of `y ↦ -(log q) h(y k)`: it is invariant on the left
  under `N_Q ∩ N'` because `m_u = 1` for `u ∈ N_Q`, and it is locally constant because
  `h(y k) = h(y₀ k)` when `k⁻¹ y₀⁻¹ y k ∈ K`, an open condition on `y`. The function `g` is
  `x ↦ ℓ(F_{s₀}(y_x k)) e^{-⟨c(x), s₀⟩}` for a chosen representative `y_x` of `x`. Writing
  `y_x k = p k'` with `p ∈ Q.P`, `k' ∈ K`, `LeviParabolic.Flat.eval_mul_unramified` gives
  `F_s(y_x k) = χ_{s-s₀}(m_p) F_{s₀}(y_x k)`, and `χ_t(m_p) = e^{⟨c(x), t⟩}` because
  `h(y_x k) = H(m_p)`.
- `isOpen_dense_ne_zero`: for analytic `D₁, D₂` on a complex normed space, neither identically
  zero, `{D₁ ≠ 0, D₂ ≠ 0}` is open and dense: a nonempty open `U` contains a point of
  `{D₁ ≠ 0}`, and then the nonempty open `U ∩ {D₁ ≠ 0}` contains a point of `{D₂ ≠ 0}`
  (`exists_mem_ne_zero_of_analyticOnNhd_univ`).
- `SameLeviFamily.IsNormalizedValue.of_eqOn_dense`,
  `SameLeviFamily.normalizedValue_eq_of_eqOn_dense`: if `J₁ = J₂` on `S` on an open dense set
  `W` of parameters, a normalized value of `J₁` is one of `J₂`, with the same holomorphic
  families and `O ∩ W` in place of `O` (`U ⊆ closure O ⊆ closure (O ∩ W)` since `O` is open
  and `W` dense). Hence the two predicates coincide and so do the values chosen by
  `SameLeviFamily.normalizedValue`.

## Proof of `LeviParabolic.eq_of_realizes_of_meromorphic`

Fix `s₀` with `D₁(s₀) ≠ 0` and `D₂(s₀) ≠ 0` and a section `f` of `I_Q(π_{s₀})`. The open
subgroup `M₀ = M ∩ K` of `M` satisfies `H = 1` on it, by the hypothesis on `Q.P ∩ K` and
`m_p = p` for `p ∈ M`. By `unramifiedFlat`, `f = F_{s₀}` for a family `F` flat for `K`. The
meromorphy clauses give, for `i = 1, 2`, analytic `a_{ij}` and flat families `b_{ij}` with
`D_i(s) J_i(s) F_s = Σ_j a_{ij}(s) b_{ij}(s)` where `D_i(s) ≠ 0`. Since `G = Q'.P K`, it
suffices to compare `J_1(s₀) f` and `J_2(s₀) f` at points `k ∈ K`, and by
`Langlands.Endoscopy.Tempered.FiniteLocal.separate` (for the smooth representation `π_{s₀}`) after a smooth functional
`ℓ` of `π_{s₀}`, which is smooth for every `π_s`.

Take `c` and `g` from `LeviParabolic.exists_twistedIntegrand` for `N' = N_{Q'}`. For
`s ∈ C_i`, the realization gives `Φ` with `Φ(N_Q y) = F_s(y k)` whose integrals against the
smooth functionals of `π_s` represent `J_i(s) F_s` at `k`; tested with `ℓ`, the integrand
`g(x) e^{⟨c(x), s⟩}` is integrable and its integral is `ℓ((J_i(s) F_s)(k))`. With
`e_i(s) = Σ_j a_{ij}(s) ℓ(b_{ij}(s₀)(k))`, analytic on `ℂⁿ`, flatness of the `b_{ij}` at `k`
gives `D_i(s) ∫ g e^{⟨c, s⟩} dμ = e_i(s)` for `s ∈ C_i` with `D_i(s) ≠ 0`. By
`mul_eq_mul_of_twistedIntegral` (`Langlands.Endoscopy.GenericIntertwining.TwistedIntegralIdentity`),
`D₂ e₁ = D₁ e₂` on `ℂⁿ`; at `s₀`, `e_i(s₀) = D_i(s₀) ℓ((J_i(s₀) f)(k))`, and cancelling
`D₂(s₀) D₁(s₀) ≠ 0` gives `ℓ((J₁(s₀) f)(k)) = ℓ((J₂(s₀) f)(k))`.

## Proof of `SameLeviFamily.normalizedValue_eq_of_realizesOn`

For `Q, Q' ∈ S`, take the denominators `D₁, D₂` and the open sets `C₁, C₂` of the
hypotheses; by the previous theorem `J₁ = J₂` for the pair on the open dense set
`{D₁ ≠ 0, D₂ ≠ 0}` (`isOpen_dense_ne_zero`). The intersection of these sets over the finitely
many pairs in `S × S` is open, and dense by the Baire property of `ℂⁿ`
(`dense_biInter_of_isOpen`); on it `J₁ = J₂` on `S`, and
`SameLeviFamily.normalizedValue_eq_of_eqOn_dense` concludes. Finiteness of `S` is used only
here, to obtain one dense open set for all pairs.
