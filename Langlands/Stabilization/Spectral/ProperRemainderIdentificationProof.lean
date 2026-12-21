import Langlands.Stabilization.Spectral.ProperRemainderIdentification

/-! # Identification of the proper Levi sum -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u w

namespace ProperFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
  (R : ProperFamily D B κ) (h : ProperInputs.{w})

include h in
/-- The determinant test for a regular class gives MW regularity of its representative. -/
theorem mwRegular (i : R.Pair) : LeviHeight.IsMWRegular (R.P i.1) B.θ i.2.rep := by
  obtain ⟨_, _, _, regular⟩ :=
    (h.heights (R.P i.1) B.θ R.geometric).2 i.2.rep i.2.val.out.property
  apply regular.mpr
  change (R.levi i.1).det i.2.val.out.val ≠ 0
  rw [← LeviDatum.classDet_mk (R.levi i.1) i.2.val.out, Quotient.out_eq]
  exact i.2.property

/-- A transfer on the fixed section models is determined by the realization formula at `B.a`. -/
theorem transfer_unique (T : ∀ i : R.Pair, (R.P i.1).Space ≃ₗᵢ[ℂ] (R.Q i).Space)
    (ht : R.Realizes h T) (i : R.Pair) : T i = (R.transfer h i).val := by
  obtain ⟨_, _, _, unique⟩ := (h.transfer F G (R.P i.1) (R.Q i) B.θ i.2.rep (R.transport i)
    (R.groupP i.1) (R.groupP_eq i.1) B.ω B.ξ (R.trivial i.1) R.rational R.continuous
    B.continuous_ξ B.normOne (transform (D := D) i.2.rep)).2.2 (R.source h i.1) (R.target h i)
  exact (unique B.a (T i) (ht i)).trans
    (unique B.a (R.transfer h i).val (R.transfer h i).property).symm

variable (s : Label F G D.hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))

/-- Every standard return map agrees with the one assembled from `ProperInputs`. -/
theorem return_unique (h₀ : StandardAtZeroStatement)
    (J : ∀ i : R.Pair, (R.Q i).Space →L[ℂ] (R.P i.1).Space)
    (hj : R.Standard J) (i : R.Pair) : J i =
    ((R.terms h s L V).intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space) := by
  obtain ⟨_, _, unique, _⟩ := (h₀ (R.Q i) (R.P i.1) (R.transport i).compatible).2
  exact (unique _ (hj i)).trans (unique _ (R.terms_standard h s L V i)).symm

end ProperFamily

set_option maxHeartbeats 800000 in
/-- The two uniqueness results identify the operators before compression. -/
theorem properRemainderIdentification : ProperRemainderIdentificationStatement.{u,w} := by
  intro hc h₀ F _ _ G _ _ _ A _ _ _ D B κ R h s L V _ _ f hf p P
  refine ⟨fun i => R.mwRegular h i, fun i => (R.transfer h i).property,
    R.terms_standard h s L V, ?_⟩
  intro T J ht hj
  rw [ProperTerms.remainder, Fintype.sum_sigma, ProperFamily.mwSum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
  have coeff := (hc (R.P l) B.θ q q.val.out (Quotient.out_eq q.val)).1
  rw [coeff, R.transfer_unique h T ht ⟨l, q⟩, R.return_unique h s L V h₀ J hj ⟨l, q⟩]
  rfl

end Langlands.Stabilization.Spectral
