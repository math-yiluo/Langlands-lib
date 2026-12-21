# Affine changes of parameters for normalized values

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 80–83. There \(R_{P'|P}(\pi_\lambda,\psi_\lambda)\) is the value at
\(\lambda\) of the meromorphic family (2.3.8)
\(r_{P'|P}(\psi_\lambda)^{-1} J_{P'|P}(\pi_\lambda)\) of
\(\lambda \in \mathfrak a^*_{M,\mathbb C}\). The value does not depend on how the
parameter space is coordinatized. Two changes of coordinates occur when such
values are compared. One is a translation: the value of the family
\(\pi_{\lambda + \mu}\) at \(\mu = 0\) is its value at \(\lambda\). The other is a
linear change of coordinates, for instance the permutation of block coordinates
that a Weyl element induces on \(\mathfrak a^*_{M,\mathbb C}\). This page states
that the values of `SameLeviFamily.IsNormalizedValue` are invariant under both.

## Statement

`NormalizedValueReparametrizationStatement.{u, v, w, w'} : Prop` quantifies over a
locally compact non-archimedean group `G`, a complex vector space `V`, complex
normed spaces `Λ` and `Λ'`, a subgroup `M`, a subgroup `K`, a set
`S : Set (LeviParabolic M)`, a family `π : Λ → Representation ℂ M V`, families
`J s : SameLeviFamily M (π s)`, scalars `r s Q Q'`, a continuous linear
equivalence `A : Λ' ≃L[ℂ] Λ`, a point `s₁ : Λ`, a point `t₀ : Λ'` and a family
`R : SameLeviFamily M (π (s₁ + A t₀))`. It asserts that

`SameLeviFamily.IsNormalizedValue K S π J r (s₁ + A t₀) R`

holds if and only if

`SameLeviFamily.IsNormalizedValue K S (fun t => π (s₁ + A t)) (fun t => J (s₁ + A t)) (fun t => r (s₁ + A t)) t₀ R`

holds (module `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`).
The type of `R` on the right is `SameLeviFamily M ((fun t => π (s₁ + A t)) t₀)`,
which is definitionally the type on the left.

## Notes

- Why the statement holds. Write `φ t = s₁ + A t`. It is a homeomorphism
  `Λ' → Λ`, and it and its inverse `s ↦ A⁻¹ (s - s₁)` are affine, hence
  analytic. Precomposition with `φ` carries families of sections `f_s` of
  `I_Q(π_s)` that are flat for `K` (`LeviParabolic.Flat`) to flat families
  `f_{φ t}` for `π ∘ φ`. Precomposition with `φ⁻¹`, followed by transport along
  `φ (φ⁻¹ s) = s`, goes back. A function `a` is analytic at `φ t₀` exactly when
  `a ∘ φ` is analytic at `t₀`. So a family `R'_s` is holomorphic at `φ t₀` on `S`
  (`SameLeviFamily.HolomorphicAt`) exactly when `R'_{φ t}` is holomorphic at
  `t₀`. The homeomorphism `φ` matches neighbourhoods of `t₀` with neighbourhoods
  of `φ t₀`, and open sets `O ⊆ U ⊆ closure O` on the two sides. The identity
  `R'_s = r_s⁻¹ J_s` for `s ∈ O` is the identity
  `R'_{φ t} = r_{φ t}⁻¹ J_{φ t}` for `t ∈ φ⁻¹ O`.
- The choice-defined value `SameLeviFamily.normalizedValue` (module
  `Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue`) is
  characterized by `IsNormalizedValue` whenever a value exists. With
  `NormalizedValueUniqueStatement`, this statement therefore identifies
  `normalizedValue K S π J r (s₁ + A t₀)` with the value at `t₀` of the
  reparametrized family on `S`, when `G = Q.P K` and `Q.HasFlatExtensions K π`
  for `Q` in `S`.
