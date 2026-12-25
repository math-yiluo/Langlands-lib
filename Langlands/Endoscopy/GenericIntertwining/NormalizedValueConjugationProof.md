# Proof of the conjugation of normalized values

The module proves
`normalizedValueConjugation : NormalizedValueConjugationStatement.{u, v, w}`, the statement
of `Langlands.Endoscopy.GenericIntertwining.NormalizedValueConjugationStatement`: for a Weyl
lift `x : Lift D E` with `x̃ ∈ K`, sets `S`, `S'` that `x` carries onto each other, and
families `J_s`, `J'_s`, `r_s`, `r'_s` that correspond under left translation by `x̃`, the
values `SameLeviFamily.normalizedValue K S π J r s₀` and
`SameLeviFamily.normalizedValue K S' (x π) J' r' s₀` satisfy `SameLeviFamily.Conjugates x`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 82–83, defines the normalized
operator as the value at `λ = 0` of the meromorphic family (2.3.8). Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §A.6, p. 151, move such an operator past left
translation. The proof below shows that the value of the analytic continuation is carried
by left translation, and uses the uniqueness of the value.

## Transport of normalized values

`SameLeviFamily.IsNormalizedValue.transport` is stated for parabolic decompositions with
Levi factors `M` and `M'`, a relation `T Q Q₁` between them, and equivalences
`Φ_s(Q, Q₁) : I_Q(π_s) ≃ I_{Q₁}(π'_s)` for `T Q Q₁`. It assumes that

- `T Q Q₁` determines `Q` from `Q₁`, and every `Q₁ ∈ S'` is `T`-related to some `Q ∈ S`;
- `Φ_s` sends families flat for `K` to families flat for `K`, and so does `Φ_s⁻¹`;
- `Φ_s ∘ (J_s)_{Q'|Q} = (J'_s)_{Q₁'|Q₁} ∘ Φ_s` and `r_s(Q, Q') = r'_s(Q₁, Q₁')` for
  `Q, Q' ∈ S`.

If `R` is a value at `s₀` of `r_s⁻¹ J_s` on `S` (`SameLeviFamily.IsNormalizedValue`), it
gives a value `R'` of `r'^{-1}_s J'_s` on `S'` with `Φ_{s₀} ∘ R_{Q'|Q} = R'_{Q₁'|Q₁} ∘ Φ_{s₀}`
whenever `Q₁, Q₁' ∈ S'`. The proof takes the holomorphic family `R''_s` witnessing the
value of `R` and puts `C_s(Q₁, Q₁') = Φ_s ∘ R''_s(Q, Q') ∘ Φ_s⁻¹`, for a chosen
`T`-preimage `Q` of `Q₁` and `Q'` of `Q₁'` (and `0` when there is none). By the
injectivity of `T` this agrees with the same expression for any preimages. Then:

- `C_s` is holomorphic at `s₀` on `S'`. A flat family `f_s` for `Q₁` gives the flat family
  `Φ_s⁻¹ f_s` for `Q`. The holomorphy of `R''` writes `R''_s(Φ_s⁻¹ f_s)` as
  `∑ a_i(s) h_i(s)` near `s₀`, so `C_s f_s = ∑ a_i(s) Φ_s h_i(s)` with flat `Φ_s h_i`.
- On the open set `O` of the value of `R`, `C_s = Φ_s ∘ r_s^{-1} J_s ∘ Φ_s⁻¹ =
  r'^{-1}_s J'_s`, with the same `U` and `O`.
- `R' = C_{s₀}`, and `C_{s₀} ∘ Φ_{s₀} = Φ_{s₀} ∘ R''_{s₀} = Φ_{s₀} ∘ R` on `S × S`. The
  preimages of elements of `S'` lie in `S` by injectivity.

## Left translation

- `LeviParabolic.ext_of_eq`: a `LeviParabolic M` is determined by `P` and `N`, since the
  other fields are propositions.
- `Lift.Transports.inj` and `Lift.Transports.unique`: `x.Transports Q Q₁` determines `Q`
  from `Q₁` and `Q₁` from `Q`, because `g ∈ Q.P ↔ x̃ g x̃⁻¹ ∈ Q₁.P`, and similarly for the
  radicals.
- `Lift.Transports.conjugator_left_eval` and `Lift.Transports.conjugator_left_symm_eval`:
  `L(x̃) f (g) = f(x̃⁻¹ g)`, and so `L(x̃)⁻¹ f (y) = f(x̃ y)`.
- `Lift.Transports.flat_left` and `Lift.Transports.flat_left_symm`: since `x̃ ∈ K`, the
  elements `x̃⁻¹ k` and `x̃ k` lie in `K` for `k ∈ K`, so `L(x̃)` and its inverse preserve
  families that are flat for `K`.

## Proof of `normalizedValueConjugation`

Take `Φ_s(Q, Q₁) = L(x̃)`, the equivalence underlying `Lift.Transports.left (π s) 1`
(the two agree because `1 • L = L`). The hypotheses of the transport hold in both
directions. Forward, with `T = x.Transports`, the hypothesis on `J` and `J'` is the
statement's hypothesis. Backward, with `T Q₁ Q = x.Transports Q Q₁` and `Φ_s⁻¹`, the
identity `Φ_s⁻¹ ∘ J'_s = J_s ∘ Φ_s⁻¹` follows from the forward one. In both directions,
membership in `S` and in `S'` corresponds.

For `Q, Q', Q₁, Q₁'` with `x.Transports Q Q₁` and `x.Transports Q' Q₁'`:

- If `J` has a normalized value, so does `J'` (forward transport), and both
  `normalizedValue`s are the zero extensions of chosen values `R` and `R'`. If `Q, Q' ∈ S`,
  then `Q₁, Q₁' ∈ S'`, and the backward transport of `R'` is a value `R̃` of `J` with
  `Φ⁻¹ ∘ R'_{Q₁'|Q₁} = R̃_{Q'|Q} ∘ Φ⁻¹`. By the uniqueness of normalized values on `S`
  (`SameLeviFamily.IsNormalizedValue.eq_of_isNormalizedValue`, which uses `G = Q.P K` and
  the flat extensions on `S`), `R̃_{Q'|Q} = R_{Q'|Q}`, which gives
  `Φ ∘ R_{Q'|Q} = R'_{Q₁'|Q₁} ∘ Φ`. Otherwise both operators are zero.
- If `J` has no normalized value, then neither has `J'`, by the backward transport, and both
  sides are zero.
