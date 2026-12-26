# Normalized values of conjugate realizations of the same-Levi integrals

Let `x : Lift D E` be a Weyl lift with representative `x̃ = x.rep`. The module conjugates
families of same-Levi operators by `x̃`. It compares the normalized values of two
meromorphic realizations under the hypotheses below, including transport of quotient
measures and equality of normalizing factors on corresponding pairs.

## Main result

`SameLeviFamily.conjugates_normalizedValue_of_realizesOn`. Let `K` be an open subgroup of
`G` with `x̃ ∈ K`, `S` a set of parabolic decompositions with Levi factor `D.M` and `S'` a
finite set of parabolic decompositions with Levi factor `E.M`, such that

- `x` carries `S` onto `S'`: whenever `x.Transports Q Q₁`, `Q ∈ S ↔ Q₁ ∈ S'`; every `Q ∈ S`
  is transported to some `Q₁`, and every `Q₁ ∈ S'` is transported from some `Q`;
- `G = Q.P K` for `Q ∈ S`, and `H : D.M →* Multiplicative (Fin n → ℤ)` is trivial on the Levi
  components of the elements of `Q.P ∩ K` for `Q ∈ S`;
- `x π` is smooth, and compact open subgroups are cofinal among the open subgroups of `E.M`;
- the σ-algebras on the quotients `(N_Q ∩ N_{Q'}) \ N_{Q'}` are Borel, and for `Q, Q' ∈ S`
  transported to `Q₁, Q₁'` the measures satisfy `∫⁻ Φ d(μ Q Q') = ∫⁻ Φ' d(μ₁ Q₁ Q₁')`
  whenever `Φ(N y) = Φ'(N₁ y')` for `y' = x̃ y x̃⁻¹`.

Let `π_s = unramifiedTwist π H q s` for `s ∈ ℂⁿ`, let `J_s` be a family for `π_s` that is
meromorphic on `S` in the compact picture of `K` (`SameLeviFamily.MeromorphicOn`) and realizes
the same-Levi integrals for `μ` on `S` (`SameLeviFamily.RealizesOn`), and let `J'_s` be a
family for `x π_s` with the same properties on `S'` for `μ₁`. If the scalars satisfy
`r_s(Q, Q') = r'_s(Q₁, Q₁')` for `Q, Q' ∈ S` transported to `Q₁, Q₁'`, then for every `s₀`
the values `SameLeviFamily.normalizedValue K S π_• J r s₀` and
`SameLeviFamily.normalizedValue K S' (x π_•) J' r' s₀` satisfy `SameLeviFamily.Conjugates x`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 79–83, defines the normalization
`R_{Q'|Q}(π_λ) = r_{Q'|Q}(π_λ)⁻¹ J_{Q'|Q}(π_λ)`. See also pp. 88–89 for left translation
and the choice of representatives. Here a Weyl representative `x̃` must transport the
quotient measures and the normalizing factors must match on corresponding pairs.
Under the main theorem's hypotheses the identity
`ℓ(x̃) R_{Q'|Q}(π_λ) = R_{x̃Q'x̃⁻¹|x̃Qx̃⁻¹}(x π_λ) ℓ(x̃)` follows by comparing
meromorphic realizations of the defining integrals in the compact picture.

## Conjugate parabolic decompositions

- `Lift.mem_target_iff`: `y ∈ E.M ↔ x̃⁻¹ y x̃ ∈ D.M`.
- `Lift.push x Q`: the decomposition `x̃ Q x̃⁻¹` with Levi factor `E.M`
  (`IsSemidirectDecomposition.conjugateWithLevi`); `Lift.transports_push`:
  `x.Transports Q (x.push Q)`.
- `Lift.pull x Q₁`: the decomposition `x̃⁻¹ Q₁ x̃` with Levi factor `D.M`;
  `Lift.transports_pull`: `x.Transports (x.pull Q₁) Q₁`.
- `conjugateSubgroup_mul_eq`: if `g L g⁻¹ = N` and `y ∈ N' ↔ a⁻¹ y a ∈ N`, then
  `(a g) L (a g)⁻¹ = N'`.
- `Lift.Transports.mem_parabolicsWithLevi_iff`: if `x.Transports Q Q₁`, then
  `Q ∈ parabolicsWithLevi std D.M ↔ Q₁ ∈ parabolicsWithLevi std E.M`. A witness `(i, g)` for
  `Q` (`g (std i) g⁻¹ = Q` with Levi factor `D.M`) gives the witness `(i, x̃ g)` for `Q₁`, and
  a witness `(i, g)` for `Q₁` gives `(i, x̃⁻¹ g)` for `Q` (`conjugateSubgroup_mul_eq`).

## The conjugate family

- `Lift.Transports.leftEquiv h π`: left translation `L(x̃) f (g) = f (x̃⁻¹ g)` as an
  equivalence `I_Q(π) ≃ I_{Q₁}(x π)` for `h : x.Transports Q Q₁`.
- `Lift.conjFamily x J`: for a family `J_s` of same-Levi families for `π_s`, the family for
  `x π_s` equal to `L(x̃) ∘ (J_s)_{Q'|Q} ∘ L(x̃)⁻¹` on a pair `Q₁, Q₁'` transported from
  `Q, Q'`, and to `0` on the other pairs. The preimages `Q, Q'` are chosen; they are unique
  (`Lift.Transports.inj`), so `Lift.conjFamily_apply` evaluates the family through any pair
  of transport proofs.
- `Lift.left_comp_eq_conjFamily_comp`: `L(x̃) ∘ (J_s)_{Q'|Q} = (x.conjFamily J s)_{Q₁'|Q₁} ∘ L(x̃)`
  whenever `x.Transports Q Q₁` and `x.Transports Q' Q₁'`, with `L(x̃) = h.left π_s 1`.
- `SameLeviFamily.MeromorphicOn.conj`: if `x̃ ∈ K` and every element of `S'` is transported
  from one of `S`, the conjugate of a family meromorphic on `S` is meromorphic on `S'`, with
  the same denominators. A flat family `f₁` on `Q₁` gives the flat family `L(x̃)⁻¹ f₁` on `Q`
  (`Lift.Transports.flat_left_symm`), and `L(x̃)` carries the flat families of the
  decomposition on `Q'` to flat families on `Q₁'` (`Lift.Transports.flat_left`).
- `SameLeviFamily.RealizesOn.conj`: under the same transport hypothesis and the
  correspondence of measures above, the conjugate of a family that realizes the same-Levi
  integrals for `μ` on `S` realizes them for `μ₁` on `S'`, on the same open sets of
  parameters (`LeviParabolic.Realizes.conj`).

## Proof of `SameLeviFamily.conjugates_normalizedValue_of_realizesOn`

Let `J'' = x.conjFamily J`. Since `G = Q.P K` and `H` is trivial on the Levi components of
`Q.P ∩ K`, the twists have flat extensions on `S` (`unramifiedFlat`), and
`Lift.left_comp_eq_conjFamily_comp` is the intertwining hypothesis of
`normalizedValueConjugation`; so the normalized values of `J` on `S` and of `J''` on `S'`
satisfy `SameLeviFamily.Conjugates x`. It remains to see that `J''` and `J'` have the same
normalized values on `S'`, by `SameLeviFamily.normalizedValue_eq_of_realizesOn` for the
representation `x π` of `E.M`, the homomorphism `H' = H ∘ x.levi⁻¹` and the finite set `S'`.
The twists match: `x π_s = unramifiedTwist (x π) H' q s` holds by definition
(`Lift.act_comp_unramifiedTwist`). The family `J''` is meromorphic and realizes the
same-Levi integrals for `μ₁` on `S'` by the two transport results above, and `J'` does so by
hypothesis. The remaining hypotheses hold on `S'`:

- `G = Q₁.P K` for `Q₁ ∈ S'`: with `Q ∈ S` transported to `Q₁`, write
  `x̃⁻¹ g x̃ = p k` with `p ∈ Q.P` and `k ∈ K`; then `g = (x̃ p x̃⁻¹)(x̃ k x̃⁻¹)` with
  `x̃ p x̃⁻¹ ∈ Q₁.P` and `x̃ k x̃⁻¹ ∈ K` since `x̃ ∈ K`.
- `H'` is trivial on the Levi components of `Q₁.P ∩ K`: for `p₁ ∈ Q₁.P ∩ K` put
  `p = x̃⁻¹ p₁ x̃ ∈ Q.P ∩ K`; the Levi component of `p₁` is `x.levi` of that of `p`
  (`projection_transport`), so `H'(m_{p₁}) = H(m_p) = 1`.
