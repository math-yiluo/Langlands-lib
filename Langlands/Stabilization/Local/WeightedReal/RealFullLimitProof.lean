import Langlands.Stabilization.Local.WeightedReal.RealFullLimit

/-! # Evaluation of the full real Levi perturbation sums -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted SimultaneousTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

section Roots

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a : Submodule ℝ E)

private lemma trivial_chambers (h : ∀ α ∈ R, restrictedRoot a α = 0) :
    parabolics R a = {∅} := by
  ext S
  rw [Finset.mem_singleton]
  constructor
  · intro hS
    obtain ⟨_, x, hx, rfl⟩ := Finset.mem_filter.mp hS
    apply Finset.eq_empty_of_forall_notMem
    intro α hα
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hα
    exact hp.ne' ((restrictedRoot_eq_zero_iff_forall_inner a α).mp (h α hm) x hx.1)
  · rintro rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      0, ⟨a.zero_mem, fun α hα hn => (hn (h α hα)).elim⟩, ?_⟩
    simp [posSet]

/-- The initial Levi coefficient for any family normalized at the empty chamber. -/
lemma leviCorrection_initial (c : Finset E → StrongDual ℝ a → ℂ) (hc : ∀ Λ, c ∅ Λ = 1) :
    leviCorrection R a a c = 1 := by
  let S := R.filter fun α => restrictedRoot a α = 0
  have hp : parabolics S a = {∅} :=
    trivial_chambers S a fun _ hm => (Finset.mem_filter.mp hm).2
  have hw : weightRegular S a = Set.univ := by
    ext Λ
    simp [weightRegular, hp, theta_empty]
  have hs : cM S a c = fun _ => 1 := by
    funext Λ
    simp [cM, hp, theta_empty, hc]
  change limUnder (𝓝[weightRegular S a] 0) (cM S a c) = 1
  rw [hw, nhdsWithin_univ, hs]
  exact tendsto_const_nhds.limUnder_eq

private lemma central_root (α : E) (hα : α ∈ R) : restrictedRoot (centralSpace R) α = 0 := by
  rw [restrictedRoot_eq_zero_iff_forall_inner]
  intro x hx
  have h : x ∈ (ℝ ∙ α)ᗮ := (show centralSpace R ≤ (ℝ ∙ α)ᗮ from iInf₂_le α hα) hx
  exact h α (Submodule.mem_span_singleton_self α)

private lemma central_approach : regularApproach R (centralSpace R) = 𝓝 0 := by
  have h : regularHeights ((restrictedRoots (centralSpace R) R).erase 0) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro H β hβ
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hm
    exact (hn (central_root R α hα)).elim
  rw [regularApproach, h, nhdsWithin_univ]

omit [FiniteDimensional ℝ E] in
private lemma central_levis : leviSpaces R (centralSpace R) = {centralSpace R} := by
  have hs (Q : Finset E) : faceSpace R (centralSpace R) Q = centralSpace R := by
    apply inf_eq_left.mpr
    exact le_iInf₂ fun α hα => iInf₂_le α (Finset.mem_filter.mp hα).1
  ext L
  rw [Finset.mem_singleton, leviSpaces, Finset.mem_image]
  constructor
  · rintro ⟨Q, _, rfl⟩
    exact hs Q
  · rintro rfl
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      0, (centralSpace R).zero_mem, ?_⟩, hs ∅⟩
    simp [posSet]

end Roots

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (D : SourceData θ)

private lemma full_equisingular (x : rationalPoints G) (C : RealCentralizer θ x) :
    Equisingular (fullLeviChart D) C := by
  have hx : (fullLeviChart D).point x = x := by
    change rationalPoints.map (𝟙 G) x * 1 = x
    simp only [mul_one, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  let B : RealCentralizer θ ((fullLeviChart D).point x) :=
    { Z := C.Z
      i := C.i
      represents := by rw [hx]; exact C.represents }
  refine ⟨B, Iso.refl _, ?_⟩
  simp [B, fullLeviChart]

variable [IsAffineHom G.X.hom]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (R : Finset E)
  (X : RealJData (fullLeviChart D) R (centralSpace R)) (p : rationalPoints G)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
  (w : rationalPoints G →* ℂˣ) (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
  [dg.IsHaarMeasure] [dh.IsHaarMeasure] (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))

private lemma only_term (L : leviSpaces R (centralSpace R))
    (r : centralSpace R → Finset E → StrongDual ℝ (centralSpace R) → ℂ)
    (hr : ∀ H Λ, r H ∅ Λ = 1) (H : centralSpace R) :
    X.perturbationSum w p dg dh f r H = X.perturbedJ w p dg dh f H L := by
  have h (K : leviSpaces R (centralSpace R)) : K.val = centralSpace R :=
    Finset.mem_singleton.mp (central_levis R ▸ K.property)
  rw [RealJData.perturbationSum, Finset.sum_eq_single_of_mem L (Finset.mem_univ _)]
  · rw [h L, leviCorrection_initial R _ _ (hr H), one_mul]
  · exact fun K _ hn => (hn (Subtype.ext ((h K).trans (h L).symm))).elim

private lemma initial_value (L : leviSpaces R (centralSpace R))
    (he : Equisingular (fullLeviChart D) (X.C p)) :
    X.perturbedJ w p dg dh f 0 L =
      equisingularJ X.A volume (X.C p) he ((X.measures p).orbit dg dh) w f := by
  have hl : L.val = centralSpace R := Finset.mem_singleton.mp (central_levis R ▸ L.property)
  have hw : X.quotientWeight p L = X.A.orbitWeight volume (X.C p) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g =>
      change X.weight L g = arthurWeight volume (fun S => -X.A.height S g)
      rw [RealJData.weight, ite_eq_left hl]
  have hd : X.density w p f.val 0 L = equisingularDensity X.A volume (X.C p) w f.val := by
    funext q
    unfold RealJData.density equisingularDensity
    simp only [hw, X.exp_zero, one_mul]
  rw [RealJData.perturbedJ, hd, X.exp_zero, one_mul, equisingularJ]

theorem realFullLimit : RealFullLimitStatement := by
  intro G _ _ _ θ D E _ _ _ _ _ R X p
  let he := full_equisingular D p (X.C p)
  refine ⟨he, ?_⟩
  intro V _ _ _ w dg dh _ _ f J
  let L : leviSpaces R (centralSpace R) :=
    ⟨centralSpace R, by rw [central_levis]; exact Finset.mem_singleton_self _⟩
  have hm (H : centralSpace R) :
      X.mwSum w p dg dh f H = X.perturbedJ w p dg dh f H L := by
    apply only_term D R X p w dg dh f L (X.correction p).mwFamily _ H
    simp [RealCorrection.mwFamily, correctionFamily, restrictedRoots]
  have ha (H : centralSpace R) :
      X.arthurSum w p dg dh f H = X.perturbedJ w p dg dh f H L := by
    apply only_term D R X p w dg dh f L (X.correction p).arthurFamily _ H
    simp [RealCorrection.arthurFamily, correctionFamily, restrictedRoots]
  have hs := funext fun H => (hm H).trans (ha H).symm
  have h0 : X.mwSum w p dg dh f 0 = J := (hm 0).trans (initial_value D R X p w dg dh f L he)
  refine ⟨hs, h0, by rw [weightedJ, arthurJ, hs], ?_⟩
  intro z hz
  rw [central_approach] at hz
  have hj : z = J :=
    (tendsto_nhds_unique (hz.mono_left (pure_le_nhds _)) (tendsto_pure_nhds _ _)).trans h0
  exact ⟨hj, by rw [weightedJ, central_approach, hz.limUnder_eq, hj]⟩

end Langlands.Stabilization.Local.WeightedReal
