import Langlands.Endoscopy.Tempered.SplitPowerSlicesStatement
import Langlands.Endoscopy.Tempered.MatrixPowerSlicesProof
import Langlands.Endoscopy.Tempered.CyclicConjugacyProof
import Langlands.Endoscopy.Tempered.SplitOrbitIsolationStatement
import Langlands.Endoscopy.Tempered.SplitOrbitScalingProof
import Langlands.Endoscopy.Tempered.SplitTraceProof
import Langlands.Endoscopy.Generic.SplitNilpotentProof

/-! # Transport of the odd-power frame in split types B and C -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open _root_.Matrix MulAction Generic Tempered HarmonicAnalysis
open scoped _root_.Matrix Matrix.Norms.Elementwise

namespace PowerSlices
variable {F : Type} [Field F] {b : Family} {n : ℕ}

private theorem odd (x : lieSpace b n F) (i : ℕ) : x.val ^ (2*i + 1) ∈ lieSpace b n F := by
  let B := gram b n F
  have hx : x.valᵀ * B = -(B * x.val) := eq_neg_of_add_eq_zero_left x.property
  have he (k : ℕ) : x.valᵀ ^ k * B = B * (-x.val) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hx, ← mul_neg, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  change (x.val ^ (2*i + 1))ᵀ * B + B * _ = 0
  rw [transpose_pow, he, (show Odd (2*i + 1) from ⟨i, rfl⟩).neg_pow, mul_neg, neg_add_cancel]

private theorem comm (z y : lieSpace b n F) : z.val * y.val - y.val * z.val ∈ lieSpace b n F := by
  let B := gram b n F
  have h₁ : z.valᵀ * B = -(B * z.val) := eq_neg_of_add_eq_zero_left z.property
  have h₂ : y.valᵀ * B = -(B * y.val) := eq_neg_of_add_eq_zero_left y.property
  change (z.val * y.val - y.val * z.val)ᵀ * B + B * (z.val * y.val - y.val * z.val) = 0
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc z.valᵀ,
    h₁, h₂, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, h₂, h₁]
  simp only [neg_mul, neg_neg, mul_sub, mul_assoc, sub_add_sub_cancel, sub_self]

private theorem separating {c : CartanLines F} (h : TraceCartan.Realizes (lieTrace b n F) c) :
    (lieTrace b n F).SeparatingLeft := by
  cases h with
  | blocks _ _ _ _ _ _ _ h _ _ _ => exact h

private theorem frame [CharZero F] (x : lieSpace b n F)
    (hx : ∀ l : ℕ, x.val ^ l = 0 ↔ size b n ≤ l) :
    let v := fun (w : lieSpace b n F) (j : Fin n) => w.val ^ (2*j.val + 1)
    LinearIndependent F (v x) ∧
      ∀ z : lieSpace b n F, Commute z.val x.val → z.val ∈ Submodule.span F (Set.range (v x)) := by
  intro v
  let _ := adjointAction b n F
  let c : Fin n → F := fun _ => 1
  have hc : ∀ i, c i ≠ 0 := fun _ => one_ne_zero
  obtain ⟨a, ha⟩ := (cyclicConjugacy F b n c hc).1 x |>.mp hx
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp ha
  let y := principalRepresentative b c a
  obtain ⟨_, _, hlin, hspan, _⟩ := splitCentralizer F b n (principalWeight b c a)
    (CyclicConjugacy.weight_ne_zero b c hc a)
  let e : Mat b n F ≃ₐ[F] Mat b n F := MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct g.val)
  have he : e y.val = x.val := congrArg Subtype.val hg
  have hv : v x = e.toLinearMap ∘ v y := by
    funext j
    change x.val ^ (2*j.val+1) = e (y.val ^ (2*j.val+1))
    rw [map_pow, he]
  rw [hv]
  refine ⟨hlin.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective), ?_⟩
  intro z hz
  have hzy : Commute (e.symm z.val) y.val := by
    rw [← he] at hz
    simpa using hz.map e.symm
  have hz' : e.symm z.val ∈ lieCentralizer y.val := ⟨(g⁻¹ • z).property, hzy⟩
  have hvy : Submodule.span F (Set.range (v y)) = lieCentralizer y.val := hspan
  rw [Set.range_comp, ← Submodule.map_span, hvy]
  exact ⟨e.symm z.val, hz', e.apply_symm_apply _⟩

private theorem degrees (n : ℕ) : (∑ j : Fin n, 2 * (2*j.val + 1)) = 2*n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

end PowerSlices
open PowerSlices

set_option maxHeartbeats 1500000 in
theorem splitPowerSlices : SplitPowerSlicesStatement := by
  intro F _ _ _ _ _ _ b n
  let G := points b n F
  let _ := adjointAction b n F
  let _ := continuousAdjointAction b n F
  let _ : SMulCommClass G F (lieSpace b n F) := ⟨fun g c z => by
    apply Subtype.ext
    change g.val.val * (c • z.val) * (g.val⁻¹).val = c • (g.val.val * z.val * (g.val⁻¹).val)
    rw [Matrix.mul_smul, Matrix.smul_mul]⟩
  let _ : LocallyCompactSpace G := locallyCompact_points b n F
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : SecondCountableTopology (Mat b n F) := secondCountableTopology_of_finiteDimensional F _
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat b n F)
  let _ : SecondCountableTopology (Mat b n F)ˣ := hval.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology
    (G : Set (Mat b n F)ˣ)
  refine matrixPowerSlices G (lieSpace b n F) _ _ _ _ _ (fun _ _ => rfl)
    (separating (splitTrace F b n)) ?_ comm ?_ ?_ (degrees n)
  · intro w j
    simpa only [one_smul] using odd w j.val
  · intro x hx
    simpa only [one_smul] using frame x hx
  · intro _ _ x hx s
    have hn : IsNilpotent x.val := ⟨_, (hx (size b n)).mpr le_rfl⟩
    obtain ⟨g, _, hg, _⟩ := splitNilpotent F b n x hn s
    exact ⟨g, hg⟩

end Langlands.Endoscopy.SplitBC
