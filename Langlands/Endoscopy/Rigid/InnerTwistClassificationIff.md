# Isomorphism classes of rigid inner twists and their cohomology classes

This module proves the first half of the classification of rigid inner twists in
Kaletha, *Rigid inner forms of real and p-adic groups* (Ann. of Math. 2016), §5.1: two rigid
inner twists `(ψ₁, z₁)`, `(ψ₂, z₂)` of a connected reductive group `G` realized by `Z → G`
are isomorphic exactly when their cocycles have the same class in `H¹(u → W, Z → G)`.
The objects (`RigidInnerTwist`, `RigidInnerTwist.Iso`, `RigidInnerTwist.cohomologyClass`)
are those of `Langlands.Endoscopy.Rigid.InnerTwist`; there a rigid inner twist is a local
isomorphism `ψ : G ⟶ G'` over the test `pointTest F K = Spec K → Spec F`, for a Galois
extension `K/F`, together with a cocycle `z` of `W` such that
`σ(ψ(σ⁻¹ g)) = ψ(z(w) g z(w)⁻¹)` on `K`-points, where `σ` is the image of `w`.

## Main results

- `RigidInnerTwist.isIsomorphic_iff_cohomologyClass_eq`: for a field `F` of characteristic
  zero, a separable closure `K` of `F`, and a connected reductive `G`,
  `t₁.IsIsomorphic t₂ ↔ t₁.cohomologyClass = t₂.cohomologyClass`.
- `RigidInnerTwist.cohomologyClass_eq_of_isIsomorphic` (any Galois `K/F`): an isomorphism
  `(f, g)` gives `z₂(w) = g z₁(w) σ(g)⁻¹`, so the two cocycles are cohomologous.
- `RigidInnerTwist.isIsomorphic_of_cohomologyClass_eq` (`K` algebraically closed and
  algebraic over `F`, `G` connected reductive): the converse.
- `RigidInnerTwist.isConnectedReductive_target`: the target of a rigid inner twist of a
  connected reductive group is connected reductive (it becomes isomorphic to `G` over `K`).

## Proof of the converse

Let `z₂(w) = a⁻¹ z₁(w) σ(a)` with `a ∈ G(K)`.

1. `localConjComposite ψ₁ ψ₂ a⁻¹` is the local isomorphism `φ = ψ₂ ∘ Ad(a⁻¹) ∘ ψ₁⁻¹` from
   the target of `ψ₁` to the target of `ψ₂`. From the twisting conditions of `ψ₁` and `ψ₂`
   and the relation between the cocycles, its effect on `K`-points commutes with every
   `σ ∈ Gal(K/F)` (`W → Gal(K/F)` is surjective).
2. `localGroupIso_toFun_arrow` expresses the value of a local isomorphism at the Galois point
   `Spec σ` through its effect on `K`-points. `localGroupIso_eq_of_isoPoints` shows that,
   over an algebraically closed `K`, a local isomorphism over `pointTest F K` from a smooth
   group to a separated one is determined by its effect on `K`-points: it passes to the
   base-change isomorphism `LocalGroupIso.toBaseChangeIso` and uses
   `hom_ext_rationalPoints` (a smooth `K`-scheme is reduced and locally of finite type,
   `baseChange_hom_ext_rationalPoints`). Hence `φ` equals its refinement along every `Spec σ`.
3. By `LocalGroupIso.toBaseChangeIso_refine` this says that the base change
   `φ_K : G₁ ×_F K ≅ G₂ ×_F K` commutes with the Galois descent data, so
   `Descent.GaloisHom.iso` descends it to an isomorphism `e : G₁ ≅ G₂` over `F`
   (the targets are affine, being connected reductive) whose base change is `φ_K`
   (`Descent.GaloisHom.baseChange_iso_hom`, `localGroupIso_ofIso_toBaseChangeIso`).
4. `(e, a⁻¹)` is an isomorphism of rigid inner twists: the condition
   `z₂(w) = g z₁(w) σ(g)⁻¹` of `RigidInnerTwist.Iso` for `g = a⁻¹` is the hypothesis, and
   `ψ₂ ∘ Ad(a⁻¹) = e ∘ ψ₁` on `K`-points holds by construction of `φ`.

For the main theorem, `K` is algebraically closed because it is separably closed and perfect
(characteristic zero), and it is algebraic and Galois over `F` as a separable closure.
