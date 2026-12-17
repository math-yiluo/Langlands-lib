import Langlands.Representation.NormalizedIntertwining.RefinementWeyl

/-! # The radical quotients before and after refinement of the inducing blocks -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining Plancherel.StandardIntertwining MeasureTheory

universe u

/-- The inclusion on representatives for the integral of a block permutation is a
homeomorphism and carries the full inversion measure to the refined one. -/
def RefinedQuotientStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape n)
    (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length)),
  letI := F.canonicalTopologicalData.topology
  let D := B.flatten S
  let τ := refinedPermutation B S σ
  let U := B.unipotentSubgroup F.Carrier
  let V := D.unipotentSubgroup F.Carrier
  let U' := targetRadical F B σ
  let V' := targetRadical F D τ
  U ≤ V ∧ ∃ h : U' ≤ V', ∃ e : QuotientSpace (U := U) U' ≃ₜ QuotientSpace (U := V) V',
    (∀ x : U', e (Induction.quotientMap _ x) =
      Induction.quotientMap _ (Subgroup.inclusion h x)) ∧
    (∀ [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μ : Measure F.Carrier) [SigmaFinite μ],
      letI : MeasurableSpace (QuotientSpace (U := U) U') := borel _
      letI : MeasurableSpace (QuotientSpace (U := V) V') := borel _
      MeasurePreserving e (inversionMeasure F.canonicalTopologicalData B μ σ)
        (inversionMeasure F.canonicalTopologicalData D μ τ))

end Langlands.Endoscopy.TwistedGL
