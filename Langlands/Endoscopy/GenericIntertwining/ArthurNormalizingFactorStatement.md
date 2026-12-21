# Multiplicativity and Weyl invariance of Arthur's normalizing factors

`ArthurNormalizingFactorStatement` states two properties of the normalizing factors
`ArthurNormalization.normalizingFactor std M C Δ λ Q Q' = r_{Q'|Q}(φ_λ)` of the module
`ArthurNormalizingFactor` (J. Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups*, AMS Colloquium Publications 61 (2013), (2.3.3), p. 80).
They are the two properties of the normalizing factors that Arthur's Proposition 2.3.1
(p. 83) uses besides the Plancherel comparison.

Fix a p-adic field `F`, an extension `E` in its common closure, conventions
`C : Conventions F E` for the local factors, a topological group `G` and a family
`std : κ → Parabolic G` of standard parabolic decompositions.

1. **Multiplicativity along additive distances.** Let `M` be a subgroup of `G` whose root Levi
   subgroups (`IsRootLevi std M L`) form a finite set. For weight data `Δ` for `M`, every twist
   `λ : ι → ℂ` and every set `S : Set (LeviParabolic M)`,
   `ScalarAdditiveOn S (chamberDistance std M) (normalizingFactor std M C Δ λ)`: for
   `Q, Q', Q'' ∈ S` with
   `chamberDistance std M Q Q'' = chamberDistance std M Q Q' + chamberDistance std M Q' Q''`,
   \[ r_{Q''|Q}(\varphi_\lambda) = r_{Q''|Q'}(\varphi_\lambda)\, r_{Q'|Q}(\varphi_\lambda). \]
   This is the scalar input `ScalarAdditiveOn` of `SameLeviGalleryStatement`, the reduction
   of Arthur's multiplicative property (2.3.9) to adjacent parabolics.

2. **Weyl invariance.** Let `x : Lift D E'` be a Weyl lift with representative `x̃`, and let
   `x.Transports Q Q₁` and `x.Transports Q' Q₁'` for `Q, Q'` with Levi factor `D.M` and
   `Q₁, Q₁'` with Levi factor `E'.M`. Let `Δ` and `Δ'` be weight data for `D.M` and `E'.M`,
   with dual weights in types `W` and `W'`, and `e : W ≃ W'` a bijection (the action of `x̃` on
   dual weights). Assume that for every root Levi subgroup `L ∈ separatingLevis std D.M Q Q'`,
   with `H = Q.P ⊓ L`:
   - the weights of `Δ'` at `(x̃ L x̃⁻¹, x̃ H x̃⁻¹)` are the images under `e` of the weights of
     `Δ` at `(L, H)`;
   - for each weight `β` of `Δ` at `(L, H)`, the pair `Δ'.pair (e β)` is equivalent to
     `Δ.pair β` (`WeilDeligneRepresentation.Equiv`, including the monodromy), and
     `Δ'.exponent (e β) λ = Δ.exponent β λ`.

   Then `normalizingFactor std E'.M C Δ' λ Q₁ Q₁' = normalizingFactor std D.M C Δ λ Q Q'`,
   that is, `r'_{Q₁'|Q₁}(x φ_λ) = r_{Q'|Q}(φ_λ)`. This is the equality of normalizing factors
   that `SameLeviNormalizedConjugationStatement` takes as a hypothesis, the normalized form of
   Arthur's conjugation property (2.3.8).

Here `x̃ H x̃⁻¹` is `conjugateSubgroup x.rep H`. The second clause only needs the weight data at
the root Levi subgroups separating `Q` and `Q'`. The statement does not say which weight data
belong to a given parameter on a given model.
