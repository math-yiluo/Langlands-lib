import Langlands.Endoscopy.CoTempered.OrderedMatching

/-! # Fubini comparison for the rational rows of the twisted Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification HarmonicAnalysis SimultaneousTransfer
open Tempered MeasureTheory TraceFormula QuotientIntegration
open scoped Classical SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u g d

namespace OrderedMatching

private def value {P : Type u} (L : Form P) (f : P) : ℂ :=
  ∫ q, L.eval f q ∂L.ν

private theorem change_variables {P P' : Type u} {D : Form P} {L : Form P'}
    {Z : Type g} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ] [SFinite D.ν]
    {f : P'} {u : Z → P} {c : ℂ}
    (t : Z × D.Q ≃ᵐ L.Q) (ht : MeasurePreserving t (μ.prod D.ν) L.ν)
    (he : ∀ q y, L.eval f (t (q,y)) = c * D.eval (u q) y)
    (hi : Integrable (L.eval f) L.ν) :
    Integrable (fun q => c * value D (u q)) μ ∧
      value L f = ∫ q, c * value D (u q) ∂μ := by
  have hp := ht.integrable_comp_of_integrable hi
  have h : (fun q => ∫ y, (L.eval f ∘ t) (q,y) ∂D.ν) =
      (fun q => c * value D (u q)) := by
    funext q
    simp only [Function.comp_apply, he, integral_const_mul, value]
  rw [← h]
  refine ⟨hp.integral_prod_left, ?_⟩
  exact (ht.integral_comp' (L.eval f)).symm.trans (integral_prod _ hp)

set_option maxHeartbeats 1800000 in
private theorem sum_split {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → LocalGroup.{g}}
    [∀ i, SecondCountableTopology (A i).X] {Γ : ι → Type g} {η : ∀ i, (A i).X →* (A i).X}
    (O : LeviOrbitFamily.{0,g,d,g} Γ (fun i => (A i).haar) η)
    (γ : ∀ i, Γ i) {P P' I J : Type u} [Fintype I] [Fintype J]
    {D : I → Form P} {D' : J → Form P'} {u : (∀ i, (A i).X) → P} {f : P'} {c : ℂ}
    (h : Splits O γ D D' u f c) (hi : ∀ j, Integrable ((D' j).eval f) (D' j).ν)
    (p : SchwartzBruhat (∀ i, (A i).X)) (hp : ∀ z, p z = ∑ j, value (D j) (u z)) :
    ∑ j, value (D' j) f = c * O.productSum γ p := by
  obtain ⟨e, he⟩ := h
  rw [← e.sum_comp, Fintype.sum_prod_type, LeviOrbitFamily.productSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  let x := fun i => O.point i (γ i) (r i)
  let μ := (O.atTuple γ r).quotient
  let w := ∏ i, O.weight i (γ i) (r i)
  let z := twistedOrbitFunction (piTwist η) x id
  let b := fun j q => c * w * value (D j) (u (z q))
  have aux : ∀ j, Integrable (b j) μ ∧ value (D' (e (r,j))) f = ∫ q, b j q ∂μ := by
    intro j
    obtain ⟨hμ, hν, t, ht, hq⟩ := he r j
    exact change_variables (D := D j) (L := D' (e (r,j))) (u := fun q => u (z q))
      (c := c * w) t ht hq (hi _)
  rw [Finset.sum_congr rfl (fun j _ => (aux j).2),
    ← integral_finsetSum _ (fun j _ => (aux j).1), ← mul_assoc]
  change (∫ q, ∑ j, b j q ∂μ) = c * w * ∫ q, twistedOrbitFunction (piTwist η) x p q ∂μ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  have hq : twistedOrbitFunction (piTwist η) x p q = p (z q) := by
    induction q using Quotient.inductionOn with
    | h y => rfl
  rw [hq, hp, Finset.mul_sum]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} {V : StableSpace F}
    (m : LocalMatching X V)

section
open scoped CategoryTheory.MonObj

private theorem source_sum (δ : m.N.rows V.E) (f : X.tests.Test) :
    Transfer.transferSum X.D (Transfer.rawFactor m.A) δ.val (m.reps δ) f =
      ∑ p, value (source m δ p) f := by
  unfold Transfer.transferSum
  rw [← Finset.sum_attach, Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro p _
  exact (integral_const_mul («μ» := (X.D.full p.val).ν) (Transfer.rawFactor m.A δ.val p.val)
    (weightedOrbit (rationalTwist X.α) p.val.val le_rfl X.D.ω
      (show SchwartzBruhat (GroupScheme.rationalPoints X.G) from f))).symm

private theorem target_sum (δ : m.N.rows V.E) (h : V.tests.Test) :
    Transfer.stableOrbitalIntegral V.S δ.val (V.S.representatives δ.val) h =
      ∑ p, value (target m δ p) h := by
  unfold Transfer.stableOrbitalIntegral
  rw [← Finset.sum_attach, Finset.univ_eq_attach]
  rfl

private theorem source_integrable [CharZero F] (ho : Transfer.OrbitalStatement.{u})
    (δ : m.N.rows V.E) (f : X.tests.Test) (p : ↥(m.reps δ).reps) :
    Integrable ((source m δ p).eval f) (source m δ p).ν :=
  ((ho.2.1 _ _ X.D).2 p.val f).1.const_mul (Transfer.rawFactor m.A δ.val p.val)

end
end OrderedMatching

open OrderedMatching

set_option maxHeartbeats 2300000 in
/-- Combine the two quotient changes of variables with normalized matching. -/
theorem orderedMatching : OrderedMatchingStatement.{u,g,d} := by
  intro ho hm F _ _ _ _ _ X X' V V' m n ι _ _ A B _ _ Γ η O E u v f h a charts eqs
  have laws := (hm _ _ _ _ _ _ n.N X'.D V'.E V'.S n.A n.measures).2.2 X'.d V'.s n.reps
  apply (laws.2.1 f h).mpr
  intro ε
  obtain ⟨γ, δ, c, hs, ht⟩ := charts ε
  obtain ⟨p, q, hp, hq, heq⟩ := eqs δ
  have src := sum_split O γ hs (source_integrable n ho ε f) p
    (fun z => (hp z).trans (source_sum m δ _))
  have tgt := sum_split E γ ht (fun j => V'.s j.val h) q
    (fun z => (hq z).trans (target_sum m δ _))
  obtain ⟨h₁, h₂⟩ := laws.1 ε (n.reps ε) (V'.S.representatives ε.val) f h
  rw [h₁, h₂, target_sum n, source_sum n, tgt, src, mul_assoc (c : ℂ) a, heq]

end Langlands.Endoscopy.CoTempered
