import Langlands.Endoscopy.Cover.Levi.Reduction
import Langlands.Endoscopy.Cover.PreimageLattice
import Langlands.Endoscopy.Cover.CanonicalEmbedding
import Langlands.Endoscopy.Cover.TorusSplitting

/-! # Dual maps in compatible gauges for a signed reduction -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u v w z l

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w} [Finite R] [Finite A]
  {D : CoverDatum F K S R} {E : CoverDatum F K T A} (f : S ⟶ T)
  (π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet)
  (P : D.TitsSystem) (Q : E.TitsSystem)

/-- The dual map over Galois in gauges related by pullback. -/
def IsReductionDual (g : ∀ p, Q.LGroup p →ₜ* P.LGroup (π.pullGauge p)) : Prop :=
  ∀ p x, g p x = ⟨analyticPull (torusLatticeHom F K f) x.left, x.right⟩

/-- The induced map on the Weil forms, retaining the Weil coordinate. -/
def IsReductionWeil {W : Type l} [Group W] [TopologicalSpace W] (q : W →ₜ* Gal(K/F))
    (h : ∀ p, weilPullback (Q.cocycle p) q →ₜ* weilPullback (P.cocycle (π.pullGauge p)) q) : Prop :=
  ∀ p x, h p x = weilPoint _ q (analyticPull (torusLatticeHom F K f) x.val.1.left) x.val.2

end CoverDatum

open AdmissibleSet

/-- The dual side of Constructions 5.1.5 and 5.4.5 and the forward case of
Proposition 5.5.1. Composition is in the reverse direction on both forms. -/
def ReductionDualStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
    (D : CoverDatum F K S R) (P : D.TitsSystem)
      {W : Type l} [Group W] [TopologicalSpace W] (q : W →ₜ* Gal(K/F)),
    D.IsReduction D (𝟙 S) (Reduction.id _) ∧
    CoverDatum.IsReductionDual (𝟙 S) (Reduction.id _) P P (fun _ => ContinuousMonoidHom.id _) ∧
    CoverDatum.IsReductionWeil (𝟙 S) (Reduction.id _) P P q (fun _ => ContinuousMonoidHom.id _) ∧
    (∀ {A : Type w} [Finite A] (C : CoverDatum F K S A) (τ : Reduction D.toAdmissibleSet C.toAdmissibleSet),
      D.IsReduction C (𝟙 S) τ → ∀ (V : C.TitsSystem) g h,
      CoverDatum.IsReductionDual (𝟙 S) τ P V g → CoverDatum.IsReductionWeil (𝟙 S) τ P V q h →
      ∀ p, (∃ e : V.LGroup p ≃ₜ* P.LGroup (τ.pullGauge p), ∀ x, e x = g p x) ∧
        ∃ e : weilPullback (V.cocycle p) q ≃ₜ* weilPullback (P.cocycle (τ.pullGauge p)) q,
          ∀ x, e x = h p x) ∧
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} {A : Type w} [Finite A]
      (E : CoverDatum F K T A) (f : S ⟶ T) (π : Reduction D.toAdmissibleSet E.toAdmissibleSet),
    D.IsReduction E f π → ∀ (Q : E.TitsSystem),
    (∀ p, adjointCocycle (torusLatticeHom F K f) (Q.cocycle p) = P.cocycle (π.pullGauge p)) ∧
    (∀ p r s, analyticPull (torusLatticeHom F K f) (E.gaugeChange p r s) =
      D.gaugeChange (π.pullGauge p) (π.pullGauge r) s) ∧
    (∃! g, CoverDatum.IsReductionDual f π P Q g) ∧
    (∃! h, CoverDatum.IsReductionWeil f π P Q q h) ∧
    (∀ g h, CoverDatum.IsReductionDual f π P Q g → CoverDatum.IsReductionWeil f π P Q q h →
      (∀ p x, (h p x).val = (g p x.val.1, x.val.2)) ∧
      (∀ p r x, g r (Q.transition p r x) = P.transition _ _ (g p x)) ∧
      ∀ {U : CommGroupScheme (Spec (CommRingCat.of F))} {B : Type z} [Finite B] (G : CoverDatum F K U B) (j : T ⟶ U)
        (ρ : Reduction E.toAdmissibleSet G.toAdmissibleSet), E.IsReduction G j ρ →
        ∀ (V : G.TitsSystem) g' h', CoverDatum.IsReductionDual j ρ Q V g' →
        CoverDatum.IsReductionWeil j ρ Q V q h' →
        D.IsReduction G (f ≫ j) (ρ.comp π) ∧
        CoverDatum.IsReductionDual (f ≫ j) (ρ.comp π) P V (fun p => (g (ρ.pullGauge p)).comp (g' p)) ∧
        CoverDatum.IsReductionWeil (f ≫ j) (ρ.comp π) P V q
          (fun p => (h (ρ.pullGauge p)).comp (h' p)))

end Langlands.Endoscopy.Cover
