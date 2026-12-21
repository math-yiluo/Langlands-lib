import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.Rigid.PairingStatement

/-! # Statements: Proposition 5.6 of Kaletha 2016 for the normalized factor (5.1) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Proposition 5.6, independence of `δ`: if the factor `Δ` of the quasi-split group `G`
transforms under stable conjugacy by the rigid pairing (`IsRigidStableFactor`), then for every
rigid inner twist `(ψ, z) : G → G'` realized by `Z` any two values of (5.1) at `(γ, δ')`
agree, whatever `δ ∈ G(F)`, tori and isomorphisms are chosen. -/
def RigidFactorIndependenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [IsGalois F K] (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    IsLocalInvariant F K inv → ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (s : ReductiveDualPlus hXH)
      (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ),
      IsRigidStableFactor iotaT hsurj XG hXG dG XH hXH dH ℓ s Δ →
      ∀ (t : RigidInnerTwist W XG.G XG.z) (gH : affinePoints XH.G (CommAlgCat.of F F))
        (δ' : t.target.affinePoints (CommAlgCat.of F F)) (v v' : ℂ),
        IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v →
        IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v' → v = v'

/-- Proposition 5.6, invariance: a value of (5.1) at `(γ, δ')` is also a value at `(γ, x δ' x⁻¹)`
for every `x ∈ G'(F)`, and, for an isomorphism `(f, g) : (ψ₁, z₁) → (ψ₂, z₂)` of rigid inner
twists realized by `Z`, a value at `(γ, f(δ'))` for `(ψ₂, z₂)`: the invariant `inv(δ, δ')`
depends only on the isomorphism class of `δ'` in `𝒞_Z(δ)`. No hypothesis on `Δ` is needed. -/
def RigidFactorInvarianceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [IsGalois F K] (W : UExtension F K) (iotaT : TorusFamily W)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (s : ReductiveDualPlus hXH)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints XH.G (CommAlgCat.of F F)) (v : ℂ),
    (∀ (t : RigidInnerTwist W XG.G XG.z) (δ' x : t.target.affinePoints (CommAlgCat.of F F)),
      IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v →
      IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH (x * δ' * x⁻¹) v) ∧
    ∀ (t₁ t₂ : RigidInnerTwist W XG.G XG.z) (e : RigidInnerTwist.Iso t₁ t₂)
      (δ' : t₁.target.affinePoints (CommAlgCat.of F F)),
      IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t₁ Δ gH δ' v →
      IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t₂ Δ gH
        (t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F F) δ') v

end Langlands.Endoscopy.Rigid
