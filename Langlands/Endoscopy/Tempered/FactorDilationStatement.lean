import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement

/-! # Retaining the two stable transversals in an ordinary comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

namespace KernelRows

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H H₁ H₂ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom H₁.X.hom] [IsAffineHom H₂.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType H₁.X.hom] [LocallyOfFiniteType H₂.X.hom]
    (K : Type) [Field K] [Algebra F K] (D : OrdinaryData G H)
    (e : Space H ≃L[F] (Space H₁ × Space H₂))

/-- Each index records an ordinary row and independent choices of rational
representatives in the two projected stable classes. -/
abbrev FactorIndex :=
  Σ r : OrdinaryRow K D, Orbits H₁ (stable H₁ K (e r.y).1) × Orbits H₂ (stable H₂ K (e r.y).2)

def factorLeft : OrbitalRows H₁ (FactorIndex K D e) :=
  ⟨fun q => q.2.1.n, fun q => q.2.1.point, fun _ _ => 1⟩

def factorRight : OrbitalRows H₂ (FactorIndex K D e) :=
  ⟨fun q => q.2.2.n, fun q => q.2.2.point, fun _ _ => 1⟩

end KernelRows

open KernelRows

/-- Retaining both choices of representatives preserves all ordinary indices
and permits simultaneous dilation of the source and the two separate factors. -/
def FactorDilationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G H H₁ H₂ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom H₁.X.hom] [IsAffineHom H₂.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType H₁.X.hom] [LocallyOfFiniteType H₂.X.hom]
    (K : Type) [Field K] [Algebra F K] [IsAlgClosure F K] (D : OrdinaryData G H)
    (e : Space H ≃L[F] (Space H₁ × Space H₂)),
    (∀ r : OrdinaryRow K D, Regular H₁ (e r.y).1 ∧ Regular H₂ (e r.y).2) →
    Function.Surjective (fun q : FactorIndex K D e => q.1) ∧
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (L : Kernel H₁ ψ) (R : Kernel H₂ ψ)
    (hp : LieTrace.Converges P) (hl : LieTrace.Converges L) (hr : LieTrace.Converges R)
    (hX : ∀ i j, Regular G ((ordinarySource K D).point i j))
    (hA : ∀ i j, Regular H₁ ((factorLeft K D e).point i j))
    (hB : ∀ i j, Regular H₂ ((factorRight K D e).point i j)) (d d₁ d₂ : ℕ),
    CoherentMeasures G P.dg P.measures → CoherentMeasures H₁ L.dg L.measures →
    CoherentMeasures H₂ R.dg R.measures →
    (∀ x, Regular G x → orbitDim G x = d) → (∀ y, Regular H₁ y → orbitDim H₁ y = d₁) →
    (∀ z, Regular H₂ z → orbitDim H₂ z = d₂) → KernelRows.Homogeneous D →
    ∀ (q : FactorIndex K D e) (a : Fˣ), ∃ q' : FactorIndex K D e, q'.1.y = a ^ 2 • q.1.y ∧
      (rows P hp (ordinarySource K D) hX q.1).Rescales
        (rows P hp (ordinarySource K D) hX q'.1) d a ∧
      (rows L hl (factorLeft K D e) hA q).Rescales (rows L hl (factorLeft K D e) hA q') d₁ a ∧
      (rows R hr (factorRight K D e) hB q).Rescales (rows R hr (factorRight K D e) hB q') d₂ a

end Langlands.Endoscopy.Tempered
