import Langlands.Endoscopy.Rigid.InnerTwist

/-! # Statements on rigid inner twists (Kaletha 2016, §3.1, §5.1) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Kaletha §3.1: for every level `(E/F, n)` the canonical map `u → u_{E/F,n}` is an
epimorphism; on `K`-points, every element of `u_{E/F,n}(K)` lifts to `u(K)`. -/
def LevelProjSurjectiveStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [IsSepClosure F K]
    (i : Level F K), Function.Surjective (levelProj i)

/-- Kaletha §5.1: the isomorphism classes of rigid inner twists of `G` realized by `Z` are
classified by `H¹(u → W, Z → G)`. Two rigid inner twists are isomorphic exactly when their
cocycles have the same class, and every class is the class of a rigid inner twist (whose
target is again connected reductive). -/
def RigidInnerTwistClassificationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [IsSepClosure F K]
    (W : UExtension F K) (G Z : GroupScheme (Spec (CommRingCat.of F))) (z : Z ⟶ G)
    [Mono z.hom.hom], IsConnectedReductive G → IsCentral z → IsFinite Z.X.hom →
    (∀ t₁ t₂ : RigidInnerTwist W G z, t₁.IsIsomorphic t₂ ↔
      t₁.cohomologyClass = t₂.cohomologyClass) ∧
    ∀ x : SchemeRigidH1 W z, ∃ t : RigidInnerTwist W G z,
      IsConnectedReductive t.target ∧ t.cohomologyClass = x

/-- Kaletha, Fact 5.1: every automorphism `(f, g)` of a rigid inner twist `(ψ, z) : G → G'` is
the inner automorphism of `G'` by the element `ψ(g)`, which lies in `G'(F)`. -/
def RigidInnerTwistAutomorphismStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [IsSepClosure F K]
    (W : UExtension F K) (G Z : GroupScheme (Spec (CommRingCat.of F))) (z : Z ⟶ G)
    (t : RigidInnerTwist W G z) (e : RigidInnerTwist.Iso t t),
    (∀ σ : K ≃ₐ[F] K, σ • isoPoints t.iso e.element = isoPoints t.iso e.element) ∧
    ∀ y : t.target.affinePoints (CommAlgCat.of F K),
      t.target.affinePointsTarget e.hom.hom (CommAlgCat.of F K) y =
        isoPoints t.iso e.element * y * (isoPoints t.iso e.element)⁻¹

/-- Kaletha §5.1: `inv(δ, δ̇')` depends neither on the choice of `g` with `ψ(g δ g⁻¹) = δ'` nor
on the object `δ̇'` of `𝒞_Z(δ)` within its isomorphism class: an isomorphism
`(f, g₀) : (ψ₁, z₁) → (ψ₂, z₂)` of rigid inner twists with `f(δ'₁) = δ'₂` preserves it. -/
def InvariantWellDefinedStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [IsSepClosure F K]
    (W : UExtension F K) (G Z : GroupScheme (Spec (CommRingCat.of F))) (z : Z ⟶ G)
    (hz : IsCentral z) (hsurj : ∀ i : Level F K, Function.Surjective (levelProj i))
    (δ : RationalPoint K G) (t₁ t₂ : RigidInnerTwist W G z) (e : RigidInnerTwist.Iso t₁ t₂)
    (d₁ : StableConjugate t₁ δ) (d₂ : StableConjugate t₂ δ),
    t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F K) d₁.point = d₂.point →
    invariant hz hsurj d₁ = invariant hz hsurj d₂

/-- Kaletha §5.1: for a rational point `δ` of a connected reductive group `G` with centralizer
`S`, the map `δ̇' ↦ inv(δ, δ̇')` is a bijection from the isomorphism classes of `𝒞_Z(δ)` onto
`H¹(u → W, Z → S)`: every class is the invariant of some `δ̇'`, and two objects with equal
invariants are isomorphic by an isomorphism of rigid inner twists carrying one point to the
other. (Kaletha states this for strongly regular `δ`, where `S` is a maximal torus; the argument,
`[Kal11, Lemma 2.1.5]`, uses only that `S` is the centralizer.) -/
def InvariantBijectionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [IsSepClosure F K]
    (W : UExtension F K) (G Z : GroupScheme (Spec (CommRingCat.of F))) (z : Z ⟶ G)
    [Mono z.hom.hom], IsConnectedReductive G → IsFinite Z.X.hom →
    ∀ (hz : IsCentral z) (hsurj : ∀ i : Level F K, Function.Surjective (levelProj i))
      (δ : RationalPoint K G),
    (∀ x : RigidH1 W ↥(pointCentralizer δ.val)
        ((pointSubgroup K z).subgroupOf (pointCentralizer δ.val)),
      ∃ (t : RigidInnerTwist W G z) (d : StableConjugate t δ),
        IsConnectedReductive t.target ∧ invariant hz hsurj d = x) ∧
    ∀ (t₁ t₂ : RigidInnerTwist W G z) (d₁ : StableConjugate t₁ δ) (d₂ : StableConjugate t₂ δ),
      invariant hz hsurj d₁ = invariant hz hsurj d₂ →
      ∃ e : RigidInnerTwist.Iso t₁ t₂,
        t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F K) d₁.point = d₂.point

end Langlands.Endoscopy.Rigid
