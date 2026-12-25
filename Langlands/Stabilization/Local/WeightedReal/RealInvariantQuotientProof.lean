import Langlands.Stabilization.Local.WeightedReal.RealInvariantQuotient
import Langlands.Stabilization.Local.WeightedReal.CutoffQuotientProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Regular orbital tests for the real invariant quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open Langlands.AlgebraicGeometry.PointTopology Langlands.QuotientIntegration
open SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}

theorem realHeight_conj {n : ℕ}
    (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (a : Fin n → ℝ) (x y : rationalPoints G) :
    realHeight χ a ((rationalTwist α).conj x y) = realHeight χ a y := by
  funext i
  have he := rationalCharacterEval_characterRestrict α.hom (χ i).val x
  rw [(χ i).property] at he
  change realHeight χ a (x⁻¹ * y * rationalPoints.map α.hom x) i = _
  unfold realHeight
  rw [map_mul, map_mul, map_inv, ← he, mul_comm _ (rationalCharacterEval (χ i).val y),
    mul_assoc, inv_mul_cancel, mul_one]

private theorem weightedOrbit_factor (p : Regular α)
    (w : rationalPoints G →* ℂˣ) (f : rationalPoints G → ℂ) :
    weightedOrbit (rationalTwist α) p.val le_rfl w f =
      fun q => weightedOrbit (rationalTwist α) p.val le_rfl w (fun _ => 1) q *
        f (cosetOrbit (rationalTwist α) p.val le_rfl q) := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    unfold weightedOrbit
    split
    · change (w x : ℂ) * f ((rationalTwist α).conj x p.val) =
        (w x : ℂ) * 1 * f ((rationalTwist α).conj x p.val)
      rw [mul_one]
    · exact (zero_mul _).symm

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (D : SourceData α) (p : Regular α)

omit [IsAffineHom G.X.hom] in
private theorem measurable_realOrbit (p : Regular α) :
    Measurable (cosetOrbit (rationalTwist α) p.val le_rfl) := by
  apply Continuous.measurable
  apply (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr
  change Continuous fun x : rationalPoints G => x⁻¹ * p.val * rationalPoints.map α.hom x
  exact (continuous_inv.mul continuous_const).mul (continuous_rationalPointMap ℝ α.hom.hom.hom)

include V in
private theorem realSource_integrableOn (h : Transfer.Archimedean.OrbitalStatement.{0})
    (K : Set (rationalPoints G)) (hK : IsCompact K) :
    IntegrableOn (weightedOrbit (rationalTwist α) p.val le_rfl D.ω (fun _ => 1))
      (cosetOrbit (rationalTwist α) p.val le_rfl ⁻¹' K) (D.orbit p).ν := by
  let := rationalPoint_t2Space ℝ G
  obtain ⟨b, hb⟩ := exists_height_cutoff_on V hK
  have hi := h.1 G V α D p b
  rw [weightedOrbit_factor] at hi
  refine hi.integrableOn.congr_fun ?_ (hK.isClosed.measurableSet.preimage (measurable_realOrbit p))
  intro q hq
  simp only [hb _ hq, mul_one]

set_option maxHeartbeats 1000000 in
private theorem continuous_realSource (h : Transfer.Archimedean.OrbitalStatement.{0})
    {n : ℕ} (χ : Fin n → {c : rationalCharacters G // characterRestrict α.hom c = c})
    (a : Fin n → ℝ) (hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ a)) :
    letI := rationalPoint_t2Space ℝ G
    OrbitalDensityStatement.{0,0,0,0,0} V (rationalPoints G) _ (D.orbit p).ν
      (cosetOrbit (rationalTwist α) p.val le_rfl)
      (weightedOrbit (rationalTwist α) p.val le_rfl D.ω (fun _ => 1)) →
    let H := realHeight χ a
    let W := Fin n → ℝ
    letI := testTopology V (rationalPoints G)
    letI := almostCompactTopology V W H
    Continuous (realSourceForm V D p h) ∧
      ∃ L : almostCompact V W H →ₗ[ℂ] ℂ, Continuous L ∧
        L.comp (includeCompactTest V W hH) = realSourceForm V D p h ∧
        (∀ f, Integrable (weightedOrbit (rationalTwist α) p.val le_rfl D.ω f.val)
          (D.orbit p).ν ∧ L f =
            Transfer.twistedOrbitalIntegral (rationalPoints.mapEquiv α) p.val (D.orbit p) D.ω f.val) ∧
        ∀ b f, sourceOrbital D p (cutoffFamily V W H f b) = b.val (H p.val) * L f := by
  let := rationalPoint_t2Space ℝ G
  intro hρ
  obtain ⟨J, hJ, he, -, hL⟩ := hρ (measurable_realOrbit p) (realSource_integrableOn V D p h)
  have hEq : J = realSourceForm V D p h := by
    apply LinearMap.ext
    intro f
    change J f = ∫ q, weightedOrbit (rationalTwist α) p.val le_rfl D.ω f.val q ∂(D.orbit p).ν
    rw [weightedOrbit_factor p]
    exact (he f).2
  subst J
  have hconst : ∀ᵐ q ∂(D.orbit p).ν,
      realHeight χ a (cosetOrbit (rationalTwist α) p.val le_rfl q) = realHeight χ a p.val := by
    apply Filter.Eventually.of_forall
    intro q
    induction q using Quotient.inductionOn with
    | _ x => exact realHeight_conj χ a x p.val
  obtain ⟨-, L, hc, hl, hi, hb⟩ := hL _ _ _ hH _ hconst
  refine ⟨hJ, L, hc, hl, ?_, hb⟩
  intro f
  change Integrable (weightedOrbit (rationalTwist α) p.val le_rfl D.ω f.val) (D.orbit p).ν ∧
    L f = ∫ q, weightedOrbit (rationalTwist α) p.val le_rfl D.ω f.val q ∂(D.orbit p).ν
  rw [weightedOrbit_factor p]
  exact hi f

set_option maxHeartbeats 1600000 in
theorem realInvariantQuotient : RealInvariantQuotientStatement := by
  intro h G _ _ _ V _ _ _ _ _ α D n χ a hH
  let := rationalPoint_t2Space ℝ G
  intro hρ
  let H := realHeight χ a
  let K := realSourceKernel V D h
  let W := Fin n → ℝ
  let := testTopology V (rationalPoints G)
  let := almostCompactTopology V W H
  let I := fun (p : Regular α) (f : almostCompact V W H) =>
    Transfer.twistedOrbitalIntegral (rationalPoints.mapEquiv α) p.val (D.orbit p) D.ω f.val
  have forms := fun p => continuous_realSource V D p h χ a hH (hρ p)
  have hcut (p : Regular α) (b : ManifoldTestFunction 𝓘(ℝ, W) W)
      (f : almostCompact V W H) :
      realSourceForm V D p h (cutoffFamily V W H f b) = b.val (H p.val) * I p f := by
    obtain ⟨L, -, -, hi, hb⟩ := (forms p).2
    exact (hb b f).trans (congrArg (b.val (H p.val) * ·) (hi f).2)
  have memK (g : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
      g ∈ K ↔ ∀ p, realSourceForm V D p h g = 0 :=
    Submodule.mem_iInf (fun p : Regular α => LinearMap.ker (realSourceForm V D p h))
  have closedK : IsClosed (K : Set (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))) := by
    have he : (K : Set _) = ⋂ p : Regular α, (realSourceForm V D p h) ⁻¹' {0} := by
      ext g
      rw [Set.mem_iInter]
      exact memK g
    rw [he]
    exact isClosed_iInter fun p => isClosed_singleton.preimage (forms p).1
  have hK : ∀ b, K ≤ K.comap (multiplyByCutoff V W hH b) := by
    intro b g hg
    apply (memK _).2
    intro p
    change realSourceForm V D p h (cutoffFamily V W H (includeCompactTest V W hH g) b) = 0
    rw [hcut]
    change b.val (H p.val) * realSourceForm V D p h g = 0
    rw [(memK g).1 hg p, mul_zero]
  refine ⟨forms, ?_, closedK, hK, cutoffQuotient V _ W W H hH K hK closedK⟩
  intro f
  have hmem : f ∈ almostCompactKernel V W H K ↔
      ∀ b, cutoffFamily V W H f b ∈ K := by
    rw [almostCompactKernel, LinearMap.mem_ker]
    exact funext_iff.trans (forall_congr' fun b => Submodule.Quotient.mk_eq_zero K)
  rw [hmem]
  constructor
  · intro hf p
    obtain ⟨b, hb⟩ := exists_height_cutoff_on W (isCompact_singleton (x := H p.val))
    have hz := (memK _).1 (hf b) p
    rw [hcut, hb _ (Set.mem_singleton _), one_mul] at hz
    exact hz
  · intro hf b
    apply (memK _).2
    intro p
    rw [hcut, show I p f = 0 from hf p, mul_zero]

end Langlands.Stabilization.Local.WeightedReal
