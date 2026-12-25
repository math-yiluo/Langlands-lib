# Proof of the compact picture for unramified twists

The module proves `unramifiedFlat : UnramifiedFlatStatement.{u, v, w}`, the statement of
`Langlands.Endoscopy.GenericIntertwining.UnramifiedFlatStatement`: if `K` is an open
subgroup with `G = Q.P K` and `H : M →* Multiplicative (ι → ℤ)` is trivial on the Levi
components of the elements of `Q.P ∩ K`, then `Q.HasFlatExtensions K (unramifiedTwist π H q)`.
It also proves the converse description of flat families,
`LeviParabolic.Flat.eval_mul_unramified`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82: the operators
\(J_{P'|P}(\pi_\lambda)\) act between spaces \(\mathcal H_P(\pi)\to\mathcal H_{P'}(\pi)\)
that do not depend on \(\lambda\), the compact picture of induced representations. The
proof below constructs the identification of the compact picture in the Library's model of
induction; it multiplies a section by a function on `G` instead of extending a function
on `K`, which gives the same family.

## Auxiliary results

- `unramifiedCharacter_add`, `unramifiedCharacter_zero`, `unramifiedCharacter_val_eq_mul`:
  the character `χ_s(m) = q^{-⟨s, H(m)⟩}` satisfies `χ_{s+t} = χ_s χ_t`, `χ_0 = 1`, and
  hence `χ_s(m) = χ_{s-s₀}(m) χ_{s₀}(m)` as complex numbers. These follow from
  `exp(a + b) = exp a · exp b` and the linearity of `s ↦ Σ_i s_i H(m)_i`.
- `unramifiedCharacter_congr`: `χ_s(m)` depends only on `H(m)`, so it may be computed with
  `H` replaced by another homomorphism taking the same value, for instance the identity of
  `Multiplicative (ι → ℤ)` at `H(m)`. (In the proof of `unramifiedFlat` this identification
  is definitional and is used without the lemma.)
- `LeviParabolic.exists_unramifiedHeight`: under the hypotheses `G = Q.P K` and
  `H(m_p) = 1` for `p ∈ Q.P ∩ K`, there is a function `h : G → Multiplicative (ι → ℤ)`
  with `h(p g) = H(m_p) h(g)` for `p ∈ Q.P`, `h(g k) = h(g)` for `k ∈ K`, and `h(k) = 1` for
  `k ∈ K`. If `a k = a' k'` with `a, a' ∈ Q.P` and `k, k' ∈ K`, then
  `a'⁻¹ a = k' k⁻¹ ∈ Q.P ∩ K`, so `H(m_{a'})⁻¹ H(m_a) = 1`. Choosing a decomposition
  `g = p(g) k(g)` for each `g` and putting `h(g) = H(m_{p(g)})`, each property compares two
  decompositions of one element: `p g = (p p(g)) k(g)`, `g k = p(g) (k(g) k)` and
  `k = 1 · k`.
- `LeviParabolic.eval_unramifiedTwist_mul`: a section `f` of `I_Q(π_s)` satisfies
  `f(p x) = δ_Q^{1/2}(p) χ_s(m_p) π(m_p) f(x)` for `p ∈ Q.P`; this is the defining
  covariance of the functions in `Representation.coindV`, with the representation of
  `Q.P` given by `twist` of the inflation of `π_s` by the character `Q.toParabolic.half`.
- `LeviParabolic.Flat.eval_mul_unramified`: if a family `f_s` of sections of `I_Q(π_s)`
  is flat for `K`, then `f_s(p k) = χ_{s-s₀}(m_p) f_{s₀}(p k)` for `p ∈ Q.P` and `k ∈ K`.
  Both sides are computed by the previous item, and `f_s(k) = f_{s₀}(k)` by flatness; the
  scalars agree by `χ_s = χ_{s-s₀} χ_{s₀}`.

## Proof of `unramifiedFlat`

Let `f` be a section of `I_Q(π_{s₀})`, fixed on the right by an open subgroup `U`, and
let `h` be the function of `LeviParabolic.exists_unramifiedHeight`. For each `s` put
`F_s(g) = χ_{s-s₀}(h(g)) f(g)`, where `χ_{s-s₀}` is computed on
`Multiplicative (ι → ℤ)` through the identity homomorphism.

- Covariance: for `p ∈ Q.P`,
  `F_s(p x) = χ_{s-s₀}(H(m_p)) χ_{s-s₀}(h(x)) δ_Q^{1/2}(p) χ_{s₀}(m_p) π(m_p) f(x)`,
  which is `δ_Q^{1/2}(p) χ_s(m_p) π(m_p) F_s(x)` because `π(m_p)` is linear and
  `χ_{s-s₀}(m_p) χ_{s₀}(m_p) = χ_s(m_p)`.
- Smoothness: for `k` in the open subgroup `U ∩ K`, `h(x k) = h(x)` and `f(x k) = f(x)`,
  so `F_s(x k) = F_s(x)`. The section is built with `Induction.smoothFunctionOf`, which takes
  the covariance and this uniform open stabilizer.
- Flatness: `h(k) = 1` for `k ∈ K`, so `F_s(k) = f(k)` for every `s`.
- Value at `s₀`: `χ_0 = 1`, so `F_{s₀} = f`, checked pointwise through the two subtype
  layers of the sections.
