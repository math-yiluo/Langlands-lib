import Langlands.Endoscopy.SimultaneousTransfer.OrbitWeights
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction

/-! # Evaluating the transfer row with either centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}

/-- Both stabilizer elements lift to the commutative group of centralizer points. -/
theorem RegularModel.commute {p : rationalPoints G} (m : RegularModel α p)
    {x y : rationalPoints G} (hx : x ∈ (rationalTwist α).centralizer p)
    (hy : y ∈ (rationalTwist α).centralizer p) : Commute x y := by
  have hr := (schemeCentralizer G α p m.Z m.i m.represents).1
  rw [← hr] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  let : IsCommMonObj m.Z.X := m.commutative
  exact (Commute.all a b).map (rationalPoints.map m.i)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The same discriminant multiplies both sides of the orbital index identity. -/
theorem Source.inv_index_mul_normalized (D : Source α) (idx : CentralizerIndexStatement.{u,u})
    (h : D.Converges) (p : Regular α) (f : SchwartzBruhat (rationalPoints G)) :
    (D.index p : ℂ)⁻¹ * D.normalized h p f = D.fullIntegral p f := by
  have hc := idx (rationalTwist α) (rationalTwist_isTopological α) p.val _ (D.le p)
    (fun _ hz _ ha => (D.model p).commute hz (D.le p ha))
    D.dg (D.neutral p) (D.full p) ⟨D.components p⟩
  have ho := (hc.2 D.ω D.continuous f (SchwartzBruhat.continuous f)).2
  change (D.index p : ℂ)⁻¹ * (sqrtDiscriminant α p.val *
    orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω f) = _
  rw [mul_left_comm, Source.index, ho]
  rfl

variable [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom]
  {N : NormData α θ} {D : Source α} {E : Auxiliary θ φ} {S : Stable E}

/-- The nonzero factor at a match forces triviality on the full stabilizer. -/
theorem Factors.centralizer_le_ker (A : Factors N D S) {δ : Regular φ} {p : rationalPoints G}
    (hp : p ∈ N.locus E δ) : (rationalTwist α).centralizer p ≤ D.ω.ker := by
  have hn : N.extend E A.Δ δ p ≠ 0 := by
    rw [NormData.extend, dite_eq_left hp]
    exact Units.ne_zero _
  have he : geometricConjugate φ (E.includeCenter 1 * δ.val) δ.val := by
    rw [map_one, one_mul]
    exact ⟨1, TwistedSpace.conj_one _ _⟩
  intro z hz
  have hz' : (rationalTwist α).conj z p = p := hz
  have h := A.law δ δ 1 he z p
  rw [hz', map_one, inv_one, Units.val_one, one_mul] at h
  change D.ω z = 1
  apply Units.ext
  apply mul_right_cancel₀ hn
  rw [Units.val_one, one_mul, ← h]

/-- Expand the singleton coefficients of a matching row on a test function. -/
theorem Factors.row_apply (A : Factors N D S) (h : D.Converges) (k : S.Converges)
    (R : ∀ δ : N.rows E, N.Representatives E δ.val) (δ : N.rows E)
    (f : SchwartzBruhat (rationalPoints G)) :
    (A.matching h k R).row δ f = N.twistRoot *
      ∑ p ∈ (R δ).reps, N.extend E A.Δ δ.val p.val * ((D.index p : ℂ)⁻¹ * D.normalized h p f) := by
  change Finsupp.linearCombination ℂ (D.normalized h) (A.coeff δ.val (R δ)) f = _
  rw [Factors.coeff, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]

/-- The inverse rational component index occurs with the neutral quotient and
is absorbed by the integral with the full quotient. -/
theorem matchingSum : MatchingSumStatement.{u} := by
  intro _ idx F _ _ _ _ _ G H J _ _ _ _ _ _ _ _ α θ φ N D E S A _ h k R δ f
  refine ⟨fun _ hp => A.centralizer_le_ker hp, ?_, ?_⟩
  · rw [A.row_apply, Weighted.transferredRegularSum, ← Finset.sum_coe_sort]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Source.index, componentIndex_eq_relIndex, div_eq_mul_inv, mul_assoc,
      mul_comm _ (D.normalized h p.val f)]
  · rw [A.row_apply]
    congr 1
    exact Finset.sum_congr rfl fun p _ => congrArg _ (D.inv_index_mul_normalized idx h p f)

end Langlands.Endoscopy.SimultaneousTransfer
