import Langlands.Endoscopy.TransferFactor.InvariantUniqueness

/-! # Stable displacement and the two conventions for the invariant -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TransferFactor
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
universe u

section
variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
  (t : affinePoints a.torus.toGrp (CommAlgCat.of F F))

/-- A simply connected conjugator taking the given point to the reference torus point. -/
def ConjugatesToReference (δ : affinePoints G (CommAlgCat.of F F))
    (k : affinePoints a.cover (CommAlgCat.of F K)) : Prop :=
  coverPoints F K a k * GaloisPoint.extend F K G δ * (coverPoints F K a k)⁻¹ =
    torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp t)

/-- Relative invariant in reference coordinates, in the order of (4.2.1). -/
def IsStableDisplacement (δ₁ δ₂ : affinePoints G (CommAlgCat.of F F))
    (c : TorusH1 F K a.scTorus) : Prop :=
  ∃ c₁ c₂, IsInvariantClass F K a δ₁ t c₁ ∧ IsInvariantClass F K a δ₂ t c₂ ∧ c = c₂ / c₁
end

/-- The relative class is represented by the transported stable conjugacy cocycle.
Its pairing determines the change of the third term at both dual elements. -/
def StableDisplacementStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
    [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
    (t : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (δ₁ δ₂ : affinePoints G (CommAlgCat.of F F))
    (k₁ k₂ : affinePoints a.cover (CommAlgCat.of F K)), CentralizerLeTorus F K a t →
    ConjugatesToReference F K a t δ₁ k₁ → ConjugatesToReference F K a t δ₂ k₂ →
    let g := k₂⁻¹ * k₁
    coverPoints F K a g * GaloisPoint.extend F K G δ₁ * (coverPoints F K a g)⁻¹ =
      GaloisPoint.extend F K G δ₂ ∧
    (∃! c, IsStableDisplacement F K a t δ₁ δ₂ c) ∧
    ∀ c, IsStableDisplacement F K a t δ₁ δ₂ c →
      (∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints a.scTorus.toGrp (CommAlgCat.of F K)))
        (hz : IsLocallyConstant z.val), lcClass z hz = c ∧
          ∀ σ, scTorusPoints F K a (z.val σ) = k₁ * (g⁻¹ * σ • g) * k₁⁻¹) ∧
      ∀ (s : Multiplicative (a.lattice K) →* ℂˣ) (κ : fixedDual (torusAction F K a.scTorus)),
        κ.val = scRestriction F K a s →
        let d := fun δ => deltaIIIOne F K a δ t s
        let d' := fun δ => deltaIIIOne F K a δ t s⁻¹
        (∃! v, HasTorusValue F K a.scTorus κ c v) ∧
        ∀ v, HasTorusValue F K a.scTorus κ c v →
          HasTorusValue F K a.scTorus κ c⁻¹ v⁻¹ ∧
          d δ₂ = v⁻¹ * d δ₁ ∧ d' δ₂ = v * d' δ₁ ∧ d' δ₁ = (d δ₁)⁻¹ ∧ d' δ₂ = (d δ₂)⁻¹

end Langlands.Endoscopy.Cover
