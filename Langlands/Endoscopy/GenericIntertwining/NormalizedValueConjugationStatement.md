# Conjugation of the values of normalized same-Levi families

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 82–83. There \(R_{P'|P}(\pi,\psi)\) is the value at \(\lambda = 0\) of the
meromorphic family (2.3.8) \(r_{P'|P}(\psi_\lambda)^{-1} J_{P'|P}(\pi_\lambda)\).
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §A.6,
p. 151, move such an operator past the left translation \(\ell(w_1, \pi_\lambda)\).
That needs \(L(\tilde x) \circ R_{Q'|Q}(\pi) = R_{\tilde x Q'\tilde x^{-1}|\tilde x
Q\tilde x^{-1}}(x\pi) \circ L(\tilde x)\). For the meromorphic families this
compatibility is assumed below for every parameter. The statement passes it to
the values at a point, which `SameLeviFamily.normalizedValue` defines by a
choice.

## Statement

`NormalizedValueConjugationStatement.{u, v, w} : Prop` quantifies over a
locally compact non-archimedean group `G`, a complex vector space `V`, a
complex normed space `Λ`, a Weyl lift `x : Lift D E` (module
`Langlands.Endoscopy.GenericIntertwining.Models`), a subgroup `K`, sets
`S : Set (LeviParabolic D.M)` and `S' : Set (LeviParabolic E.M)`, a family
`π : Λ → Representation ℂ D.M V`, families `J s : SameLeviFamily D.M (π s)` and
`J' s : SameLeviFamily E.M (x.act (π s))`, scalars `r s Q Q'` and `r' s Q₁ Q₁'`,
and a parameter `s₀`. It asserts that if

1. the representative `x.rep` of the lift lies in `K`;
2. every `g : G` is `p * k` with `p ∈ Q.P` and `k ∈ K`, for every `Q` in `S`;
3. `Q.HasFlatExtensions K π` for every `Q` in `S` (module
   `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`);
4. whenever `x.Transports Q Q₁`, `Q ∈ S` if and only if `Q₁ ∈ S'`;
5. every `Q` in `S` is transported by `x` to some `Q₁`, and every `Q₁` in `S'`
   is the transport of some `Q`;
6. for every `s`, all `Q, Q'` in `S` and all transports
   `h : x.Transports Q Q₁`, `h' : x.Transports Q' Q₁'`,
   `(h'.left (π s) 1).comp (J s Q Q') = (J' s Q₁ Q₁').comp (h.left (π s) 1)`,
   that is, `L(x̃) ∘ (J_s)_{Q'|Q} = (J'_s)_{Q₁'|Q₁} ∘ L(x̃)` with
   `L(x̃) f (g) = f (x̃⁻¹ g)`;
7. for every `s`, all `Q, Q'` in `S` and all transports to `Q₁, Q₁'`,
   `r s Q Q' = r' s Q₁ Q₁'`;

then
`SameLeviFamily.Conjugates x (SameLeviFamily.normalizedValue K S π J r s₀)
(SameLeviFamily.normalizedValue K S' (fun s => x.act (π s)) J' r' s₀)`
(modules `Langlands.Endoscopy.GenericIntertwining.SameLeviFamily` and
`Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue`).

## Notes

- Why the statement holds. Since `x̃ ∈ K`, the translation `L(x̃)` and its
  inverse carry families of sections flat for `K` to families flat for `K`,
  because `x̃⁻¹ k ∈ K` for `k ∈ K`. So they preserve holomorphy at `s₀` in the
  compact picture (`SameLeviFamily.HolomorphicAt`). Hypotheses 1–3 also give
  `G = Q₁.P K` and `Q₁.HasFlatExtensions K (x π)` for `Q₁` in `S'`. A
  `LeviParabolic` is determined by its fields `P` and `N`, so hypothesis 5
  gives a bijection between `S` and `S'`. Conjugating a value of `r_s⁻¹ J_s` on
  `S` by `L(x̃)` gives a value of `r'_s⁻¹ J'_s` on `S'` by hypotheses 6 and 7,
  and conversely. If neither family has a value, both sides are zero. Otherwise
  the uniqueness of values (`NormalizedValueUniqueStatement`) on `S` and on
  `S'` identifies the two choices made by `normalizedValue`. Off `S × S`,
  hypothesis 4 makes both sides zero.
- The statement uses the same parameter `s` on both sides. When the conjugated
  family is parametrized differently, for instance by an unramified twist of
  `x π` whose block coordinates are permuted by the Weyl element, a linear
  change of parameters is needed before this statement applies.
- `SameLeviNormalizedConjugationStatement` is the corresponding statement for
  the normalized family `J.normalize r` at a single parameter.
