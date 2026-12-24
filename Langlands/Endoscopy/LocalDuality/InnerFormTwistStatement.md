# The inner form defined by a cocycle modulo the centre

`Langlands.Endoscopy.LocalDuality.InnerFormTwistStatement : Prop` states
that a locally constant cochain `c : Gal(K/F) → G(K)` that is a cocycle up to
the centre defines an `F`-form `H` of `G`: a group scheme over `F` whose base
change to `K` is identified with `G_K`, the identification carrying the Galois
action on `H(K)` to the action twisted by `c`. It is the construction of
twisted forms by Galois descent in J.-P. Serre, *Galois cohomology*, Springer
1997, I §5.3 (twisting, printed p. 47) and III §1.3 (forms of algebraic groups,
printed pp. 123–124), for the cocycle `σ ↦ Int(c(σ))` with values in the inner
automorphisms of `G_K`.

## Setting

* `F` is a field, `K` a separable closure of `F` (`IsSepClosure F K`), and
  `Γ = Gal(K/F) = K ≃ₐ[F] K` with the Krull topology;
* `G` is a group scheme over `Spec F` with affine structure morphism, locally
  of finite type, and `z : Z ⟶ G` is central (`IsCentral z`);
* `G(K)` is `G.affinePoints (CommAlgCat.of F K)` with the Galois action
  `σ • g`;
* `c : Γ → G(K)` is locally constant and its defect
  `c(στ)⁻¹ (c(σ) σ(c(τ)))` is the image under `z` of a `K`-point of `Z`.

No hypothesis on the characteristic of `F` is made.

## Conclusion

There are a group scheme `H` over `Spec F`, with affine structure morphism and
locally of finite type, and an isomorphism of group schemes over `K`

`e : GaloisPointComparison.baseChanged F K H ≅ GaloisPointComparison.baseChanged F K G`

such that the induced bijection `Φ : H(K) → G(K)`, defined as
`baseChangeCoeffEquiv F K G ∘ rationalPoints.map e.hom ∘ (baseChangeCoeffEquiv F K H)⁻¹`,
satisfies

`Φ(σ • h) = c(σ) · σ(Φ(h)) · c(σ)⁻¹` for all `σ ∈ Γ` and `h ∈ H(K)`.

## Mathematical origin

Conjugation by the central defect is trivial, so `σ ↦ Int(c(σ))` is a
`1`-cocycle of `Γ` with values in the automorphism group of `G_K`, and the
semilinear automorphisms `Int(c(σ)) ∘ σ` of `K[G] = F[G] ⊗_F K` form an action
of `Γ`. Since `c` is locally constant on the compact group `Γ`, it is constant
on the cosets of an open normal subgroup, on which this action is the standard
one; so every element of `K[G]` has an open stabilizer. Galois descent for
`K`-vector spaces with a continuous semilinear action (Serre, III §1.1,
Proposition 1 and Lemma 1, printed pp. 121–122, which cite Serre, *Local
fields*, X §2) gives the `F`-algebra `F[H] = K[G]^Γ` with `F[H] ⊗_F K = K[G]`; the
Hopf algebra structure descends because it commutes with the twisted action,
and `F[H]` is of finite type because `K[G]` is. Over `K` the identification
is `e`, and a `K`-point of `H` is a `K`-point of `G` on which the twisted
action is `σ ↦ c(σ) σ(·) c(σ)⁻¹`. This is Serre's twisted variety `_cV`
(III §1.3, Proposition 5 and its Corollary, printed p. 124), applied to `G`
with the inner cocycle.

The module states the proposition and does not prove it.
