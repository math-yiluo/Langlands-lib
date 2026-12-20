import Langlands.Endoscopy.Weighted.TransportedTwist

/-! # The surviving twist count for a reductive integral model -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u v w

/-- For each surviving `y`, the index of the connected centralizer in
the rational part of `y I_η y⁻¹` counts all surviving double classes. -/
def HyperspecialTwistIndexStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let A := CommAlgCat.of F (SeparableClosure F)
    let j := twistRationalMap F G
    ∀ {X : Type v} {B : TwistedSpace (G.affinePoints A) X} (T : HyperspecialTwistData M B)
      {Y : Type w} (t : Y → G.affinePoints A),
    TwistRepresentatives Γ ⊤ T.I t →
    let survives := fun i => twistSurvives Γ B ⊤ T.base T.unit (t i)
    Finite {i // survives i} ∧
      (∀ i, survives i ↔ ∃ g : rationalPoints G, B.conj (j g * t i)⁻¹ T.base ∈ T.unit) ∧
      ∀ i, survives i → (rationalTwistSubgroup j T.N (t i)).relIndex
        (rationalTwistSubgroup j T.I (t i)) = Nat.card {l // survives l}

end Langlands.Endoscopy.Weighted
