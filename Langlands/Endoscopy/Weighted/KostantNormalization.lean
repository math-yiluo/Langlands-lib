import Langlands.Endoscopy.Weighted.KostantCorrection
import Langlands.Endoscopy.Weighted.OrdinaryVariation

/-! # Absolute ordinary-class factors with a Kostant base point -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo
open LocalDuality StableOrbit TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u v w t

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {Γ : Type t} [Group Γ] {B : Type v} [Group B] [MulDistribMulAction Γ B]
  {X : Type w} [MulAction Γ X] [MulAction B X]

/-- Split coordinates for the geometric group and its Lie algebra.
The Cartan vector has invariant characteristic and the two unipotent
subgroups are preserved by descent. -/
structure KostantChart (Γ : Type t) [Group Γ] (B : Type v) [Group B]
    [MulDistribMulAction Γ B] (X : Type w) [MulAction Γ X] [MulAction B X]
    (z : RegularCartan p) where
  group : B ≃* Lie.AffinePoints G K
  lie : X ≃ Additive (lieKernel G K)
  act (b : B) (x : X) : lie (b • x) = adjoint G K (group b) (lie x)
  plus (σ : Γ) (b : B) : group b ∈ kostantUPlus p → group (σ • b) ∈ kostantUPlus p
  minus (σ : Γ) (b : B) : group b ∈ kostantUMinus p → group (σ • b) ∈ kostantUMinus p
  stable (σ : Γ) : ∃ z' : RegularCartan p,
    lie (σ • lie.symm z.vector) = z'.vector ∧
    z'.x.comp (toralInvariants K p.rootDatum).val = z.x.comp (toralInvariants K p.rootDatum).val

/-- The cocycle is given by the inversion-set formula for every Weyl
transition and reduced expression. -/
def IsPinnedCorrection {z : RegularCartan p} {c : p.base.support → ℤ}
    (D : KostantChart Γ B X z) (r : KostantRootMaps p c) (m : Cocycle Γ B) : Prop :=
  ∀ σ : Γ,
    let H' := D.lie (σ • D.lie.symm z.vector)
    (∃! w, IsCartanTranslate z w H') ∧
      ∀ w, IsCartanTranslate z w H' →
        (∃ L, IsReducedSimpleWord p w L) ∧
          ∀ L, IsReducedSimpleWord p w L → D.group (m.val σ) = r.correction z w L

set_option maxHeartbeats 1600000 in
/-- In the pinning determined by the principal triple, the base factor
is one and absolute factors agree with the positive transporter weight
at the inverse dual parameter in cup coordinates. -/
def KostantNormalizationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
  ∀ (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic K p.base →
  ∀ (B : Type v) [Group B] [MulDistribMulAction (K ≃ₐ[F] K) B]
    (X : Type w) [MulAction (K ≃ₐ[F] K) X] [MulAction B X]
    [SMulDistribClass (K ≃ₐ[F] K) B X] (Y : MulAction.fixedPoints (K ≃ₐ[F] K) X)
    (h : ∀ b : B, IsLocallyConstant (fun σ : K ≃ₐ[F] K => σ • b))
    (e : isotropy B Y ≃* affinePoints T.toGrp (CommAlgCat.of F K))
    (he : ∀ (σ : K ≃ₐ[F] K) a, e (σ • a) = σ • e a)
    (z : RegularCartan p) (D : KostantChart (K ≃ₐ[F] K) B X z),
    IsKostantValue p z.vector (D.lie Y.val) →
      (∃ c, IsPrincipalExpansion p c ∧ Nonempty (KostantRootMaps p c)) ∧
      ∀ c, IsPrincipalExpansion p c → ∀ r : KostantRootMaps p c,
      ∃ m : Cocycle (K ≃ₐ[F] K) B, IsLocallyConstant m.val ∧ IsPinnedCorrection D r m ∧
        ∃ C : B, C • D.lie.symm z.vector = Y.val ∧ (∀ σ, m.val σ = C⁻¹ * (σ • C)) ∧
        ∀ a : B, a • D.lie.symm z.vector = Y.val →
          (∀ δ₀, HasOrdinaryClass e m a a⁻¹ δ₀ ↔ δ₀ = 1) ∧
          ∀ (b : Transporter B Y) (g : B), a * g = b.val⁻¹ →
            (∃! δ, HasOrdinaryClass e m a g δ) ∧
            ∀ δ, HasOrdinaryClass e m a g δ →
              δ = mapContinuousH1 e.toMonoidHom he (invariant B Y h b) ∧
              ∀ d, IsTorusClassMap F K T d → ∀ κ : fixedDual (torusAction F K T),
                (torsionRestriction _ κ ((d δ)⁻¹) : ℂ) = transporterWeight h e he d κ⁻¹ b

end Langlands.Endoscopy.Weighted
