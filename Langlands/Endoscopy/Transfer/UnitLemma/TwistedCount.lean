import Langlands.Endoscopy.Weighted.HyperspecialTwistIndex
import Langlands.Endoscopy.Weighted.HyperspecialTwistModel

/-! # Rational fixed components and integral twisted classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted

universe u v w l

/-- Waldspurger §5.7(ii,iii) with the constant computed from Galois-fixed
components of `I`, for any presentation of the finite component group. -/
def TwistedCountStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let A := CommAlgCat.of F (SeparableClosure F)
    let j := twistRationalMap F G
    ∀ {X : Type v} {B : TwistedSpace (G.affinePoints A) X} (T : HyperspecialTwistData M B),
    T.base ∈ T.unit → (∃ e : M.Hom M T.α.asIso.hom, IsIso e.hom) →
    ∀ {C : Type w} [CommGroup C] [Finite C] (q : T.I →* C),
    Function.Surjective q → q.ker.map T.I.subtype = T.N →
    let fixed := {c : C | ∃ a : T.I, q a = c ∧ ∀ σ : Γ, (σ • a.val)⁻¹ * a.val ∈ T.N}
    (∀ c, c ∈ fixed ↔ ∃ x ∈ M.integralPoints, ∃ h : j x ∈ T.I, q ⟨j x, h⟩ = c) ∧
    (T.N.comap j).relIndex (T.I.comap j) = Nat.card fixed ∧
    ∀ {Y : Type l} (t : Y → G.affinePoints A), TwistRepresentatives Γ ⊤ T.I t →
    let survives := fun i => ∃ g : rationalPoints G, B.conj (j g * t i)⁻¹ T.base ∈ T.unit
    Finite {i // survives i} ∧ Nat.card {i // survives i} = Nat.card fixed ∧
    ∀ i, survives i → (rationalTwistSubgroup j T.N (t i)).relIndex
      (rationalTwistSubgroup j T.I (t i)) = Nat.card fixed

end Langlands.Endoscopy.Transfer.UnitLemma
