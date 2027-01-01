import Langlands.Endoscopy.Cover.Levi.ReductionLift
import Langlands.Endoscopy.Cover.Levi.ReductionDual
import Langlands.Endoscopy.Cover.Levi.LocalInputs

/-! # Naturality of the genuine correspondence for a signed reduction -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme AdmissibleSet LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u v w l

/-- Local conclusions for one signed set and one ordinary correspondence. -/
def CoverDatum.HasReductionLLC {F K : Type u} [Field F] [Field K] [Algebra F K]
    [TopologicalSpace F] [TopologicalSpace K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
    (D : CoverDatum F K S R) {W : Type l} [Group W] [TopologicalSpace W]
    (q : W →ₜ* Gal(K/F)) (art : Subgroup W → W → Kˣ)
    (J : ordinaryCocycles (torusAction F K S) q →* (Lie.AffinePoints S.toGrp F →ₜ* ℂˣ)) : Prop :=
  D.IsDoubleCover ∧ (∃ χ, D.IsChi χ ∧ D.IsContinuous χ) ∧
    Nonempty D.Gauge ∧ Nonempty D.TitsSystem ∧
    ∀ P : D.TitsSystem, ∃! Φ, P.IsCorrespondence q art J Φ

/-- Local inputs in characteristic zero or from their arbitrary-characteristic
forms, followed by the genuine correspondence square for every representative. -/
def ReductionCorrespondenceStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
    (D : CoverDatum F K S R) {W : Type l} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* Gal(K/F)) (art : Subgroup W → W → Kˣ)
    (J : ordinaryCocycles (torusAction F K S) q →* (Lie.AffinePoints S.toGrp F →ₜ* ℂˣ)),
    IsTorus S.toGrp → Function.Surjective q → D.IsArtinFamily q art →
    IsOrdinaryTorusLLC (torusAction F K S) q J →
    (IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S).toGrp →
      D.IsInductionCompatible q art J → (CharZero F ∨ SignedLocalInputsStatement.{u,v,l}) →
      D.HasReductionLLC q art J) ∧
    (D.HasReductionLLC q art J → IsStabilizerNorm q art →
      ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} {A : Type w} [Finite A]
        (E : CoverDatum F K T A) (f : S ⟶ T) (π : Reduction D.toAdmissibleSet E.toAdmissibleSet)
        (L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ)),
      D.IsReduction E f π → E.IsArtinFamily q art → IsOrdinaryTorusLLC (torusAction F K T) q L →
      E.HasReductionLLC q art L → IsNaturalTorusLLC (torusLatticeHom F K f) q L J (TorusLLC.pointsHom f) →
      (∃! g, D.IsReductionLift E f π g) ∧
      ∀ (P : D.TitsSystem) (Q : E.TitsSystem),
        (∃! h, CoverDatum.IsReductionDual f π P Q h) ∧
        (∃! k, CoverDatum.IsReductionWeil f π P Q q k) ∧
        ∀ g h k Φ Ψ, D.IsReductionLift E f π g → CoverDatum.IsReductionDual f π P Q h →
          CoverDatum.IsReductionWeil f π P Q q k → P.IsCorrespondence q art J Φ →
          Q.IsCorrespondence q art L Ψ → ∀ θ : GenuineCharacter E.inl,
          ∃! δ : GenuineCharacter D.inl, δ.val = θ.val.comp g ∧
            ∀ p (φ : ParameterLift (Q.cocycle p) q), Ψ p θ = Quot.mk _ φ →
              ∃ ψ : ParameterLift (P.cocycle (π.pullGauge p)) q,
                ψ.val = (h p).comp φ.val ∧ Φ (π.pullGauge p) δ = Quot.mk _ ψ ∧
                ∀ w, k p (weilPoint _ q (φ.val w).left w) = weilPoint _ q (ψ.val w).left w)

end Langlands.Endoscopy.Cover
