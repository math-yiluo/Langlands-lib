import Langlands.Endoscopy.LocalDuality.KappaCharacter
import Langlands.Endoscopy.StableOrbit.Orbital

/-! # Local κ-weights of stable orbits -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois StableOrbit TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u v w z

/-- The complex coefficient of an orbit using a character on the identified stabilizer. -/
def orbitWeight {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {A : Type v} [CommGroup A] [MulDistribMulAction Γ A]
    {B : Type w} [Group B] [MulDistribMulAction Γ B] {X : Type z}
    [MulAction Γ X] [MulAction B X] [SMulDistribClass Γ B X]
    {x : MulAction.fixedPoints Γ X} (e : isotropy B x ≃* A)
    (he : ∀ (σ : Γ) a, e (σ • a) = σ • e a)
    (χ : LocallyConstantH1 Γ A →* ℂˣ) (c : LocallyConstantH1 Γ (isotropy B x)) : ℂ :=
  (χ (mapContinuousH1 e.toMonoidHom he c) : ℂ)

/-- A solution of the twisted descent equation gives the inverse transporter.
Its class and κ-weight use the given cocycle with positive sign. -/
def KappaTransporterStatement : Prop :=
  KappaCharacterStatement.{u,v} → TorusDualityStatement.{u} →
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
  ∀ (Y : Type v) [AddCommGroup Y] (ρ : Representation ℤ (K ≃ₐ[F] K) Y)
    (L : Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F K T)),
    (∀ σ ν, torusAction F K T σ (L ν) = L (ρ σ ν)) →
  ∀ κ : fixedDual ρ, ∃! χ : TorusH1 F K T →* ℂˣ, IsKappaCharacter F K T L κ.val χ ∧
    ∀ (B : Type w) [Group B] [MulDistribMulAction (K ≃ₐ[F] K) B]
      (X : Type z) [MulAction (K ≃ₐ[F] K) X] [MulAction B X]
      [SMulDistribClass (K ≃ₐ[F] K) B X] (x : MulAction.fixedPoints (K ≃ₐ[F] K) X)
      (h : ∀ b : B, IsLocallyConstant (fun σ : K ≃ₐ[F] K => σ • b))
      (e : isotropy B x ≃* affinePoints T.toGrp (CommAlgCat.of F K))
      (he : ∀ (σ : K ≃ₐ[F] K) a, e (σ • a) = σ • e a)
      (j : Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
      (hj : IsLocallyConstant j.val) (g : B),
      (∀ σ, g⁻¹ * (e.symm (j.val σ)).val * (σ • g) = 1) →
      ∃ b : Transporter B x, b.val = g⁻¹ ∧
        mapContinuousH1 e.toMonoidHom he (invariant B x h b) = lcClass j hj ∧
        orbitWeight e he χ (invariant B x h b) = (χ (lcClass j hj) : ℂ)

end Langlands.Endoscopy.LocalDuality
