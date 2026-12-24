import Langlands.Endoscopy.GeometricTransfer.ArchStableCovariance
import Langlands.Endoscopy.GeometricTransfer.CentralTranslation

/-! # Central pullbacks of archimedean orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean QuotientIntegration
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open CentralTranslation (regular)
open private shiftReps projectedAdjoint from Langlands.Endoscopy.SimultaneousTransfer.StableSeparation
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]

/-- Identify the full stabilizer Haar measures by the identity on points. -/
def Aligned (B : Measures α) (z : centralPoints G) : Prop :=
  ∀ p : Regular α, B.Transport p (regular α z p) 1

theorem orbital_pull (B : Measures α) {z : centralPoints G} (hz : Aligned B z)
    (p : Regular α) (χ : rationalPoints G →* ℂˣ) (f : rationalPoints G → ℂ) :
    orbital (rationalTwist α) (regular α z p).val le_rfl (B.orbit (regular α z p)) χ f =
      orbital (rationalTwist α) p.val le_rfl (B.orbit p) χ (fun x => f (z.val * x)) := by
  let : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let q := regular α z p
  have hc : (rationalTwist α).centralizer q.val = (rationalTwist α).centralizer p.val := by
    ext x
    change (rationalTwist α).conj x (z.val * p.val) = z.val * p.val ↔ _
    rw [rationalTwist_conj_mul α z.property, mul_right_inj]
    rfl
  obtain ⟨e, he, hm⟩ := hz p
  obtain ⟨u, hu, _, hp⟩ := conjugateMeasure _ _ _ (B.orbit q).closed 1 e
    (by simpa only [inv_one, one_mul, mul_one] using he) B.dg (B.orbit p).dh (B.orbit q).dh
    hm (B.orbit p).ν (B.orbit p).compat
  let R := weightedOrbit (rationalTwist α) q.val le_rfl χ f
  let P := weightedOrbit (rationalTwist α) p.val le_rfl χ (fun x => f (z.val * x))
  have hR (a : LeftQuotient ((rationalTwist α).centralizer p.val)) : R (u a) = P a := by
    induction a using Quotient.inductionOn with
    | h y =>
      rw [hu, one_mul]
      by_cases hχ : (rationalTwist α).centralizer p.val ≤ χ.ker
      · have hχ' : (rationalTwist α).centralizer q.val ≤ χ.ker := hc.symm ▸ hχ
        simp only [R, P, weightedOrbit, dite_eq_left hχ, dite_eq_left hχ', descend_mk]
        rw [show q.val = _ from CentralTranslation.regular_val α z p,
          rationalTwist_conj_mul α z.property]
      · have hχ' : ¬ (rationalTwist α).centralizer q.val ≤ χ.ker := hc.symm ▸ hχ
        simp only [R, P, weightedOrbit, dite_eq_right hχ, dite_eq_right hχ']
        rfl
  refine (MeasurePreserving.integral_comp' (f := u.toMeasurableEquiv)
    (hp _ (B.orbit q).compat) R).symm.trans ?_
  change (∫ a, R (u a) ∂(B.orbit p).ν) = _
  simp_rw [hR]
  rfl

variable (D : SourceData α) (M : Neutral D) (S : StableData E)
  (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]

/-- Pull back by left multiplication on the source. -/
def pull (z : centralPoints G) :
    Module.End ℂ (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) where
  toFun f := ⟨fun x => f.val (z.val * x),
    f.property.1.comp (contMDiff_const.mul contMDiff_id),
    f.property.2.comp_homeomorph (Homeomorph.mulLeft z.val)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The pullback upstairs keeps the inverse central character and compact projected support. -/
def pullAux (w : centralPoints J) : Module.End ℂ (aux S W).tests where
  toFun g := ⟨fun x => g.val (w.val * x), by
    refine (SetLike.ext_iff.mp (aux_eq S W) _).mpr ?_
    obtain ⟨hg, he, K, hK, hk⟩ := (toAux S W g).property
    refine ⟨hg.comp (contMDiff_const.mul contMDiff_id), ?_,
      (fun a => (E.project w.val)⁻¹ * a) '' K,
      hK.image (continuous_const.mul continuous_id), ?_⟩
    · intro c x
      dsimp only
      rw [← mul_assoc, (SimultaneousTransfer.commute_of_mem_center w.property
        (E.includeCenter c)).eq, mul_assoc]
      exact he c _
    · intro x hx
      exact ⟨_, hk _ hx, by dsimp only; rw [map_mul, inv_mul_cancel_left]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {z : centralPoints G} {w : centralPoints J}

theorem sourceOrbital_pull (hz : Aligned D.toMeasures z) (p : Regular α)
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    sourceOrbital D (regular α z p) f = sourceOrbital D p (pull V z f) :=
  orbital_pull _ hz p D.ω f.val

/-- Translate a stable transversal point by point. -/
def translateReps (w : centralPoints J) {δ : Regular φ} (T : StableRepresentatives φ δ) :
    StableRepresentatives φ (regular φ w δ) := shiftReps w.property T

theorem raw_stable_pull (hw : Aligned S.toMeasures w) (δ : Regular φ)
    (T : StableRepresentatives φ δ) (g : (aux S W).tests) :
    stableOrbitalIntegral S (regular φ w δ) (translateReps w T) (toAux S W g) =
      stableOrbitalIntegral S δ T (toAux S W (pullAux S W w g)) := by
  change (∑ q ∈ T.reps.map (regular φ w),
    orbital (rationalTwist φ) q.val le_rfl (S.orbit q) 1 g.val) = _
  rw [Finset.sum_map, stableOrbitalIntegral]
  exact Finset.sum_congr rfl fun q _ => orbital_pull _ hw q 1 g.val

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem adjoint_pull (α : G ≅ G) (z : centralPoints G) (p : Regular α) :
    adjointAt α (regular α z p).val = adjointAt α p.val :=
  adjointAt_mul_of_mem_center α z.property p.val

theorem index_pull (z : centralPoints G) (p : Regular α) :
    index D M (regular α z p) = index D M p := by
  let q := regular α z p
  have hq := (M.model q).represents
  change (endomorphismFixedSubgroup (adjointAt α (regular α z p).val).hom).IsRepresentedBy
    (M.model q).i at hq
  rw [adjoint_pull] at hq
  have hn := neutralPoints_eq_of_isRepresentedBy hq (M.model p).represents
  have he : (rationalTwist α).centralizer q.val = (rationalTwist α).centralizer p.val := by
    ext x
    change (rationalTwist α).conj x (z.val * p.val) = z.val * p.val ↔ _
    rw [rationalTwist_conj_mul α z.property, mul_right_inj]
    rfl
  change componentIndex (neutralPoints (M.model q).i) ((rationalTwist α).centralizer q.val) = _
  rw [hn, he]
  rfl

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

omit [IsAffine G.X.left] in
theorem root_pull (α : G ≅ G) (z : centralPoints G) (p : Regular α) :
    targetRoot (regular α z p) = targetRoot p := by
  unfold targetRoot adjointDifferential
  rw [adjoint_pull]

theorem source_pull (h : SourceConverges D V) (hz : Aligned D.toMeasures z)
    (p : Regular α) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    source D M V h (regular α z p) f = source D M V h p (pull V z f) := by
  rw [source_apply, source_apply, index_pull, root_pull, sourceOrbital_pull D V hz]

theorem individual_pull (k : StableConverges S W) (hw : Aligned S.toMeasures w)
    (p : Regular φ) (g : (aux S W).tests) :
    individual S W k (regular φ w p) g = individual S W k p (pullAux S W w g) := by
  have hd : adjointAt θ (E.project (regular φ w p).val) = adjointAt θ (E.project p.val) :=
    projectedAdjoint E (adjoint_pull φ w p)
  change (Real.sqrt (absF (movingDet (adjointDifferential θ (E.project (regular φ w p).val)))) : ℂ) *
    orbital (rationalTwist φ) (regular φ w p).val le_rfl (S.orbit (regular φ w p)) 1 g.val = _
  unfold adjointDifferential
  rw [hd, orbital_pull _ hw p 1 g.val]
  rfl

theorem stable_pull (k : StableConverges S W) (hs : S.Coherent) (hw : Aligned S.toMeasures w)
    (T U : ∀ δ : Regular φ, StableRepresentatives φ δ) (δ : Regular φ) (g : (aux S W).tests) :
    stable S W k U (regular φ w δ) g = stable S W k T δ (pullAux S W w g) := by
  let hr := U (regular φ w δ)
  have he : (∑ q ∈ hr.reps, individual S W k q g) =
      ∑ q ∈ (translateReps w (T δ)).reps, individual S W k q g := by
    refine (translateReps w (T δ)).sum_translate hr E 1 (self_translate E _) _ _ ?_
    intro q p x hx
    simpa using individual_translate S W k hs p q 1 x hx g
  rw [stable, stable, LinearMap.sum_apply, LinearMap.sum_apply, he]
  change (∑ q ∈ (T δ).reps.map (regular φ w), individual S W k q g) = _
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun p _ => individual_pull S W k hw p g

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
