import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordRecognition
import Langlands.Covering.KazhdanPatterson.KPLeviInducedJacquetShuffle
import Langlands.Covering.KazhdanPatterson.KPRootDataSupportMatrix
import Langlands.Tactic.KernelApplication

/-! # Transport of a cuspidal Jacquet quotient between block shapes -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 1500000 in
/-- If an irreducible `Y` embeds into `W` and into a cuspidal induction, then `W`
has a nonzero map into that induction whenever `W` embeds into a cuspidal
induction. The two inducing Levis may have different block sizes. -/
theorem exists_ne_zero_induction_map_of_common_subrepresentation
    (I I' : Finset (Fin (r - 1))) :
    letI := D.topology
    ∀ (A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (A' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      A.IsIrreducible → A'.IsIrreducible →
      IsKPStandardCuspidal σ D hn I A → IsKPStandardCuspidal σ D hn I' A' →
    ∀ (Y W : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)),
      Y.IsIrreducible →
      Y.IsSubrepresentation ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj A) →
      Y.IsSubrepresentation W →
      W.IsSubrepresentation ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I')).obj A') →
      ∃ f : W ⟶ (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj A, f ≠ 0 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro A A' hA hA' hAc hA'c Y W hY hj hi hk
  obtain ⟨j, hj⟩ := hj
  obtain ⟨i, hi⟩ := hi
  obtain ⟨k, hk⟩ := hk
  let _ : Y.representation.IsIrreducible := hY
  let _ : Nontrivial Y := CuspidalSupport.nontrivial_of_isIrreducible Y.representation
  have hj0 : j ≠ 0 := fun h => hom_ne_zero_of_injective j hj
    (congrArg (fun f => SmoothRep.hom f) h)
  let hI := Finset.subset_univ I
  let Jac := kpLeviJacquet.{u, u} σ D hn hI
  let geo := kpLeviParabolicGeometry F r n σ D hn
  let _ : (kpLeviInduction.{u, u} σ D hn hI).PreservesZeroMorphisms :=
    RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners _
      (kpLeviInduction_mapsShortExactIntertwiners σ D hn hI (geo.2.2.1 I _ hI))
  let adj := kpLeviFirstAdjunction σ D hn hI
  let p := (adj.homEquiv Y A).symm j
  have hp : p ≠ 0 := by
    intro hp0
    apply hj0
    have h := (adj.homEquiv Y A).apply_symm_apply j
    change adj.homEquiv Y A p = j at h
    rw [hp0, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero] at h
    exact h.symm
  have hfin : (Jac.obj W).HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective (Jac.map k)
      (ExactSmoothTransport.map_injective _ (kpLeviJacquet_mapsShortExactIntertwiners σ D hn
        hI (geo.2.1 I _ hI)) k hk)
      (kpLeviJacquet_kpLeviInduction_hasFiniteLength σ D hn (Finset.subset_univ I') hI A' hA' hA'c)
  obtain ⟨q, hq⟩ := exists_surjective_kpLeviJacquet_of_injective σ D hn I i hi A hA hAc p hp hfin
  let _ : A.representation.IsIrreducible := hA
  obtain ⟨f, x, hx⟩ := exists_kpLeviInduction_hom_ne_zero_of_surjective σ D hn
    kpLeviParabolicGeometry hI W A (CuspidalSupport.nontrivial_of_isIrreducible A.representation) q hq
  exact ⟨f, fun h => hx (by rw [h]; rfl)⟩

/-- A lift of a minimal representative conjugates the datum `τ` to an irreducible
quasicuspidal Jacquet quotient of `A` on a refinement of the coarse shape. -/
def HasKPRefinedJacquetConjugate
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (B C : BlockShape r)
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε C) : Prop :=
  ∃ (S : BlockRefinement B) (w : Equiv.Perm (Fin r))
    (g : σ.Extension) (_ : projection σ g = GeneralLinear.permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ leviPreimage (B.flatten S) σ ↔ g⁻¹ * x * g ∈ leviPreimage C σ)
    (X : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (B.flatten S)),
    IsMinimalRepresentative C B w ∧ CuspidalSupport.ConjugatesLevi (F := F) C (B.flatten S) w ∧
    (letI := D.topology; X.obj.IsIrreducible ∧
      IsKPLeviQuasicuspidal σ D hn (B.flatten S) X.obj.representation ∧
      Nonempty ((conjugationFunctor g hg).obj τ.obj ≅ X.obj) ∧
      ∃ φ : (refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn).obj A.obj ⟶ X.obj, φ ≠ 0)

set_option maxHeartbeats 2500000 in
/-- A nonzero map from the induction of `A` to a cuspidal induction of `τ`
gives a conjugate of `τ` that is a relative Jacquet quotient of `A`.
The conjugate blocks refine the coarse induction shape. -/
theorem exists_refinedJacquet_conjugate_of_induced_map
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (B C : BlockShape r) (I J : Finset (Fin (r - 1)))
    (hI : kpRootShape r I = C) (hJ : kpRootShape r J = B)
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hA : letI := D.topology; A.obj.IsIrreducible)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε C)
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (hτc : letI := D.topology; IsKPLeviQuasicuspidal σ D hn C τ.obj.representation)
    (f : letI := D.topology;
      (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ J)).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D J hJ) A.obj) ⟶
      (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I hI) τ.obj))
    (hf : f ≠ 0) : HasKPRefinedJacquetConjugate σ D hn ε B C A τ := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let eI := kpShapeLeviEquiv σ D I hI
  let AI := SmoothRep.pullback (kpShapeLeviEquiv σ D J hJ) A.obj
  let τI := SmoothRep.pullback eI τ.obj
  have hAI : AI.IsIrreducible := (smoothPullback_isIrreducible_iff _ _).mpr hA
  have hAadm : AI.IsAdmissible :=
    kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory J AI hAI
  have hτI : τI.IsIrreducible := (smoothPullback_isIrreducible_iff _ _).mpr hτ
  have hτIc : IsKPStandardCuspidal σ D hn I τI :=
    isKPStandardCuspidal_of_shape σ D hn I hI τ.obj hτc
  obtain ⟨w, hw, q, hq⟩ := exists_kpLeviJacquet_map_ne_zero_of_induced_map σ D hn
    kpLeviCuspidalTheory (Finset.subset_univ I) (Finset.subset_univ J) AI hAadm τI hτI hτIc f hf
  let J' := conjugateRoots I w.val
  have hJ' : J' ⊆ J := conjugateRoots_subset hw
  obtain ⟨S, hS⟩ := Aubert.exists_refinement_of_cuts_subset B (kpRootShape r J')
    (hJ ▸ kpRootShape_cuts_subset hJ')
  let g := kpPermutationLift σ w.val
  have hgP := projection_kpPermutationLift σ w.val
  let hgJ := kpLeviRepresentative_conjugation σ w hw
  have hg : ∀ x : σ.Extension, x ∈ leviPreimage (B.flatten S) σ ↔
      g⁻¹ * x * g ∈ leviPreimage C σ := by
    rw [← hI, hS]
    exact hgJ
  have hwmin : IsMinimalRepresentative C B w.val := by
    rw [← hI, ← hJ]
    exact w.2.1
  have hconj : CuspidalSupport.ConjugatesLevi (F := F) C (B.flatten S) w.val := by
    rw [← hI, hS]
    exact conjugatesLevi_of_conj_mem_iff σ hgP hgJ
  let τJ' := (conjugationFunctor g hgJ).obj τI
  let eJ' := kpShapeLeviEquiv σ D J' hS.symm
  let Xo := SmoothRep.pullback eJ'.symm τJ'
  let eX : (conjugationFunctor g hg).obj τ.obj ≅ Xo :=
    (conjugationFunctor g hg).mapIso (SmoothRep.pullbackSymmIso eI τ.obj).symm ≪≫
      conjugationPullbackShapeIso σ D hI hS.symm g hgJ hg τI
  have hXg : genuineSmoothProperty (leviCoefficientInclusion σ (B.flatten S)) ε Xo :=
    GenuineSmoothRep.property_of_injective _ ε eX.inv (SmoothRep.hom_hom_injective eX.symm)
      (genuineSmoothProperty_conjugationFunctor σ D ε g hg τ.obj τ.property)
  let X : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (B.flatten S) := ⟨Xo, hXg⟩
  have hτJ' : τJ'.IsIrreducible :=
    (smoothPullback_isIrreducible_iff (conjugationEquiv g hgJ) τI).mpr hτI
  have hX : Xo.IsIrreducible := (smoothPullback_isIrreducible_iff _ _).mpr hτJ'
  have hτJ'c : IsKPStandardCuspidal σ D hn J' τJ' :=
    IsKPStandardCuspidal.of_conjugate σ D hn kpLeviParabolicGeometry kpLeviParabolicStages
      kpLeviCuspidalGeometricLemma (Finset.subset_univ I) (Finset.subset_univ J') τI τJ' hτIc g
      (by rw [kpStandardLevi_univ]; trivial) ⟨w.val, hgP⟩ hgJ ⟨Iso.refl _⟩
  let E := SmoothRep.pullbackSymmIso eJ'.symm τJ'
  have hXc : IsKPLeviQuasicuspidal σ D hn (B.flatten S) Xo.representation :=
    isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape σ D hn J' hS.symm Xo
      (IsKPStandardCuspidal.of_iso σ D hn E.symm hτJ'c)
  let R := refinedCoveredFineJacquetKPLeviIso σ D hn B S hJ' hS.symm hJ A.obj
  refine ⟨S, w.val, g, hgP, hg, X, hwmin, hconj, hX, hXc, ⟨eX⟩, ?_⟩
  apply exists_ne_zero_of_kpShapeLeviEquiv_pullback σ D J' hS.symm _ _ (R.hom ≫ q ≫ E.inv)
  intro hz
  have hzero : R.hom ≫ q ≫ E.inv = 0 := by exact_conv hz
  have hz' : q ≫ E.inv = 0 := (cancel_epi R.hom).mp (by simpa only [Limits.comp_zero] using hzero)
  exact hq ((cancel_mono E.inv).mp (by simpa only [Limits.zero_comp] using hz'))

end Langlands.KazhdanPatterson
