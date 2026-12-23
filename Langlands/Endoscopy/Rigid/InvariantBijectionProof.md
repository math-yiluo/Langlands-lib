# Proof that the invariant `inv(δ, δ̇')` classifies `𝒞_Z(δ)`

This module proves the Library statement
`Langlands.Endoscopy.Rigid.InvariantBijectionStatement` from
`Langlands.Endoscopy.Rigid.InnerTwistStatement`, in arbitrary universe `u`:

```lean
theorem Langlands.Endoscopy.Rigid.invariantBijection :
    InvariantBijectionStatement.{u}
```

The result is from T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`), §5.1 (printed p. 593). There Kaletha
writes that "the usual argument (e.g. [Kal11, Lemma 2.1.5])" shows that `δ̇₁ ↦ inv(δ, δ̇₁)` is a
bijection from the isomorphism classes of `𝒞_Z(δ)` onto `H¹(u → W, Z → S)`, where
`S = Cent(δ, G)`. Let `F` have characteristic zero with separable closure `K`, let `G` be
connected reductive over `F`, let `z : Z → G` be a central monomorphism from a finite group
scheme, and let `δ ∈ G(F)` (a `K`-point fixed by `Gal(K/F)`) have centralizer `S(K)` in `G(K)`.
The statement then has two parts:

- every class in `H¹(u → W, Z → S)` is `inv(δ, δ̇')` for some object `δ̇'` of `𝒞_Z(δ)`, and
  the target of the twist can be taken connected reductive;
- two objects with the same invariant are related by an isomorphism of rigid inner twists that
  carries one rational point to the other.

The statement module is imported unchanged, and the proof adds no hypothesis. It uses only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The module imports `Langlands.Endoscopy.Rigid.InnerTwistClassificationIff` (the descent of
Galois-equivariant local isomorphisms, connected reductivity of targets) and
`Langlands.Endoscopy.Rigid.InnerTwistExistence` (rigid inner twists with a prescribed cocycle).

## Declarations

- `RigidInnerTwist.exists_iso_of_cocycle_eq`: let `K/F` be a Galois extension (the instances
  `IsGalois F K` and `Algebra.IsAlgebraic F K`) with `K` algebraically closed, let `G` be
  connected reductive, and let `b ∈ G(K)` satisfy
  `z₂(w) = b z₁(w) w(b)⁻¹` for all `w`. Then there is an isomorphism `e : Iso t₁ t₂` of rigid
  inner twists with `e.element = b`. The proof is that of
  `RigidInnerTwist.isIsomorphic_of_cohomologyClass_eq`, with the element `b` named in the
  conclusion:
  1. The local isomorphism `localConjComposite t₁.iso t₂.iso b`, i.e.
     `φ = ψ₂ ∘ Ad(b) ∘ ψ₁⁻¹`, commutes with every `σ ∈ Gal(K/F)` on `K`-points. This follows
     from the twisting conditions of `t₁` and `t₂` and the relation between the cocycles.
  2. `φ` therefore equals its refinement along every Galois point `Spec σ`
     (`localGroupIso_eq_of_isoPoints`, `localGroupIso_toFun_arrow`).
  3. The targets `G₁`, `G₂` of `t₁`, `t₂` are connected reductive
     (`RigidInnerTwist.isConnectedReductive_target`), hence smooth and affine. The base change
     of `φ` commutes with the descent data and descends to an isomorphism `e : G₁ ≅ G₂` over
     `F` (`Descent.GaloisHom.iso`). The pair `(e, b)` satisfies both conditions of
     `RigidInnerTwist.Iso`.
- `centralizerRigidCocycle δ s` is a rigid cocycle `s` with values in `S(K)`, viewed as a rigid
  cocycle with values in `G(K)`. It is `mapRigidCocycle` along the inclusion `S(K) → G(K)`, and
  `centralizerRigidCocycle_apply` gives its values.
- `StableConjugate.ofCentralizer t δ ht` applies to a rigid inner twist `t = (ψ, z)` whose
  cocycle takes values in `S(K)`. It is the object `(ψ, z, ψ(δ))` of `𝒞_Z(δ)` with conjugating
  element `1`. The point `ψ(δ)` is rational: for `w ↦ σ`, the twisting condition
  (`RigidInnerTwist.twist_apply`) and `σ⁻¹ δ = δ` give `σ(ψ(δ)) = ψ(z(w) δ z(w)⁻¹)`, and
  `z(w)` commutes with `δ`. The constant function `σ ↦ σ • 1 = 1` is locally constant.
- `exists_stableConjugate_invariant_eq` (surjectivity) represents a class by a cocycle `s` with
  values in `S(K)`. Then `exists_rigidInnerTwist_of_cocycle` (with `hG.isAffineHom` and the
  affineness of the finite morphism `Z.X.hom`) gives a rigid inner twist `t` whose cocycle is
  exactly `centralizerRigidCocycle δ s`. For `d = StableConjugate.ofCentralizer t δ`, the
  invariant cocycle `w ↦ 1⁻¹ z(w) w(1)` is `s`, so `invariant hz hsurj d` is the class of `s`
  (coboundary element `1`). The target is connected reductive by
  `RigidInnerTwist.isConnectedReductive_target`.
- `exists_iso_of_invariant_eq` (injectivity) starts from equal invariants of `d₁` and `d₂` with
  conjugating elements `g₁` and `g₂`. Equality gives `a ∈ S(K)` with
  `g₂⁻¹ z₂(w) w(g₂) = a⁻¹ g₁⁻¹ z₁(w) w(g₁) w(a)`, that is,
  `z₂(w) = b z₁(w) w(b)⁻¹` for `b = g₂ a⁻¹ g₁⁻¹`. `RigidInnerTwist.exists_iso_of_cocycle_eq`
  gives an isomorphism `e = (f, b)`, and its compatibility `ψ₂ ∘ Ad(b) = f ∘ ψ₁` gives
  `f(δ'₁) = f(ψ₁(g₁ δ g₁⁻¹)) = ψ₂(g₂ a⁻¹ δ a g₂⁻¹) = ψ₂(g₂ δ g₂⁻¹) = δ'₂`, since `a`
  commutes with `δ`.
- `invariantBijection`: `K` is algebraically closed because it is separably closed and perfect
  (characteristic zero). It is algebraic over `F` as a separable closure. The two conjuncts are
  `exists_stableConjugate_invariant_eq` and `exists_iso_of_invariant_eq`.

The hypothesis that `δ` is strongly regular in Kaletha's text is not used, as the statement's
Markdown explains. The argument uses only that `S(K)` is the centralizer of `δ` in `G(K)`.
