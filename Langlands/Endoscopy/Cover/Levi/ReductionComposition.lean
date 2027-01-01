import Langlands.Endoscopy.Cover.Levi.ReductionLift
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters

/-! # Identity, composition and factorization of lifts of signed reductions -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme AdmissibleSet
open scoped _root_.CategoryTheory.MonObj

universe u v w z

/-- The intermediate datum on the source torus with the target signed set
and the target labels pulled back along the torus morphism. -/
def CoverDatum.pullLabels {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {A : Type w} [Finite A]
    (E : CoverDatum F K T A) (f : S ⟶ T) : CoverDatum F K S A where
  toAdmissibleSet := E.toAdmissibleSet
  label a := (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ E.label a
  galois σ a := by rw [E.galois, characterLattice.galoisRepresentation_precompose]
  negative a := by rw [E.negative, Preadditive.comp_neg]

/-- Functoriality of the quotient lift, its equivalence over the identity,
its unchanged coordinates for the common signed set and its factorization
into these two cases. -/
def ReductionCompositionStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
    (D : CoverDatum F K S R), IsTorus S.toGrp → D.IsDoubleCover →
    ((∃ χ, D.IsChi χ) → D.IsReductionLift D (𝟙 S) (Reduction.id _) (ContinuousMonoidHom.id _)) ∧
    (∀ {A : Type w} [Finite A] (B : CoverDatum F K S A) (τ : Reduction D.toAdmissibleSet B.toAdmissibleSet),
      D.IsReduction B (𝟙 S) τ → B.IsDoubleCover → D.IsQuadraticReduction B τ → (∃ χ, B.IsChi χ) →
      ∃ e : D.DoubleCover ≃ₜ* B.DoubleCover,
        D.IsReductionLift B (𝟙 S) τ (ContinuousMonoidHom.toContinuousMonoidHom e)) ∧
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} {A : Type w} [Finite A]
      (E : CoverDatum F K T A) (f : S ⟶ T),
    let M := E.pullLabels f
    M.IsReduction E f (Reduction.id _) ∧
    (M.IsDoubleCover → E.IsDoubleCover → (∃ χ, E.IsChi χ) →
      ∃ h, M.IsReductionLift E f (Reduction.id _) h ∧
        ∀ x : M.lifts, ∃ y : E.lifts, E.forgetLift y = TorusLLC.pointsHom f (M.forgetLift x) ∧
          (∀ O, y.val.2 O = x.val.2 O) ∧ ∀ ε, h (M.toCover (ε, x)) = E.toCover (ε, y)) ∧
    ∀ (π : Reduction D.toAdmissibleSet E.toAdmissibleSet), D.IsReduction E f π →
    D.IsReduction M (𝟙 S) π ∧
    (M.IsDoubleCover → E.IsDoubleCover → D.IsQuadraticReduction E π → (∃ χ, E.IsChi χ) →
      ∃ (e : D.DoubleCover ≃ₜ* M.DoubleCover) (h : M.DoubleCover →ₜ* E.DoubleCover),
        D.IsReductionLift M (𝟙 S) π (ContinuousMonoidHom.toContinuousMonoidHom e) ∧
        M.IsReductionLift E f (Reduction.id _) h ∧
        D.IsReductionLift E f π (h.comp (ContinuousMonoidHom.toContinuousMonoidHom e))) ∧
    ∀ {U : CommGroupScheme (Spec (CommRingCat.of F))} {B : Type z} [Finite B]
      (G : CoverDatum F K U B) (j : T ⟶ U) (ρ : Reduction E.toAdmissibleSet G.toAdmissibleSet),
      IsTorus T.toGrp → E.IsReduction G j ρ → G.IsDoubleCover → (∃ χ, G.IsChi χ) →
      ∀ g h, D.IsReductionLift E f π g → E.IsReductionLift G j ρ h →
        D.IsReduction G (f ≫ j) (ρ.comp π) ∧ D.IsReductionLift G (f ≫ j) (ρ.comp π) (h.comp g)

end Langlands.Endoscopy.Cover
