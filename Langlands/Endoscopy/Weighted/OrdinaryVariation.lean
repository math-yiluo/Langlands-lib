import Langlands.Endoscopy.LocalDuality.KappaTransporter

/-! # Ordinary labels and variation from a fixed regular representative -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open LocalDuality StableOrbit TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u v w r

/-- The ordinary label on the quasi-split group, expressed in the base stabilizer.
`c` carries the Cartan representative to the base point, `g` takes the given
representative back to the Cartan, and `m` is the normalizer cocycle. -/
def HasOrdinaryClass {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {A : Type v} [CommGroup A] [MulDistribMulAction Γ A]
    {B : Type w} [Group B] [MulDistribMulAction Γ B] {X : Type r}
    [MulAction Γ X] [MulAction B X] {x : MulAction.fixedPoints Γ X}
    (e : isotropy B x ≃* A) (m : Cocycle Γ B) (c g : B)
    (δ : LocallyConstantH1 Γ A) : Prop :=
  ∃ (z : Cocycle Γ A) (hz : IsLocallyConstant z.val), lcClass z hz = δ ∧
    ∀ σ, (e.symm (z.val σ)).val = c * (g * (σ • g)⁻¹ * (m.val σ)⁻¹) * c⁻¹

/-- Positive evaluation in the given cocharacter coordinates, for a transporter
from the base to the selected representative of a rational class. -/
def transporterWeight {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {A : Type v} [CommGroup A] [MulDistribMulAction Γ A]
    {B : Type w} [Group B] [MulDistribMulAction Γ B] {X : Type r}
    [MulAction Γ X] [MulAction B X] [SMulDistribClass Γ B X]
    {x : MulAction.fixedPoints Γ X} (h : ∀ b : B, IsLocallyConstant (fun σ : Γ => σ • b))
    (e : isotropy B x ≃* A) (he : ∀ (σ : Γ) a, e (σ • a) = σ • e a)
    {Y : Type*} [AddCommGroup Y] {ρ : Representation ℤ Γ Y}
    (d : LocallyConstantH1 Γ A ≃* Multiplicative (TorsionCoinvariants ρ))
    (κ : fixedDual ρ) (b : Transporter B x) : ℂ :=
  orbitWeight e he ((torsionRestriction ρ κ).comp d.toMonoidHom) (invariant B x h b)

/-- In the same class coordinates the inverse ordinary-class factor varies
by the positive transporter weight for the inverse dual parameter. A compatible
lift of the base point trivializes its ordinary class. -/
def OrdinaryVariationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    (∃! d, IsTorusClassMap F K T d) ∧
    ∀ (d : TorusH1 F K T ≃* TorusClasses F K T) (κ : fixedDual (torusAction F K T)),
      let s := torsionRestriction (torusAction F K T) κ
      let χ := (torsionRestriction (torusAction F K T) κ⁻¹).comp d.toMonoidHom
      (IsTorusClassMap F K T d → IsKappaCharacter F K T (LinearEquiv.refl ℤ _) (κ⁻¹).val χ) ∧
      ∀ (B : Type w) [Group B] [MulDistribMulAction (K ≃ₐ[F] K) B]
        (X : Type r) [MulAction (K ≃ₐ[F] K) X] [MulAction B X]
        [SMulDistribClass (K ≃ₐ[F] K) B X] (x : MulAction.fixedPoints (K ≃ₐ[F] K) X)
        (h : ∀ b : B, IsLocallyConstant (fun σ : K ≃ₐ[F] K => σ • b))
        (e : isotropy B x ≃* affinePoints T.toGrp (CommAlgCat.of F K))
        (he : ∀ (σ : K ≃ₐ[F] K) a, e (σ • a) = σ • e a),
        (∀ b b' : Transporter B x, rationalClass B x b = rationalClass B x b' →
          transporterWeight h e he d κ b = transporterWeight h e he d κ b') ∧
      ∀ (m : Cocycle (K ≃ₐ[F] K) B), IsLocallyConstant m.val →
      ∀ (Z : X) (c : B), c • Z = x.val → (∀ σ, m.val σ • (σ • Z) = Z) →
        (∃! δ₀, HasOrdinaryClass e m c c⁻¹ δ₀) ∧
        ∀ δ₀, HasOrdinaryClass e m c c⁻¹ δ₀ →
          ((∃ C : B, C • Z = x.val ∧ ∀ σ, m.val σ = C⁻¹ * (σ • C)) →
            δ₀ = 1 ∧ s ((d δ₀)⁻¹) = 1) ∧
          ∀ (b : Transporter B x) (g : B), c * g = b.val⁻¹ →
            (∃! δ, HasOrdinaryClass e m c g δ) ∧
            ∀ δ, HasOrdinaryClass e m c g δ →
              δ * δ₀⁻¹ = mapContinuousH1 e.toMonoidHom he (invariant B x h b) ∧
              (↑(s ((d δ)⁻¹) / s ((d δ₀)⁻¹)) : ℂ) = transporterWeight h e he d κ⁻¹ b

end Langlands.Endoscopy.Weighted
