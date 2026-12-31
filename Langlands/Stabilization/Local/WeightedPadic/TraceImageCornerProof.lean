import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationSpan
import Langlands.Stabilization.Local.WeightedPadic.TwistedDensity
import Langlands.Representation.Jacquet.FixedVectorCategoryProof
import Langlands.Representation.Jacquet.BlockCompressionProof
import Langlands.Representation.Families.InducedTwistsDetectionHelpers
import Langlands.Representation.Aubert.General.StandardFamilyStructure
import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.Representation.Hecke.HomomorphismLeft
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Uniform compression of tempered twisted traces at a splitting level -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open HarishChandraSchwartz GroupAction Jacquet Jacquet.FixedVectorSplitting
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

namespace Corner

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

open Aubert.General Renard.AlgebraicFamily.InducedTwistsDetection BruhatTits.SpecialCompact in
private theorem splittingLevel (H : Level M) :
    ∃ K : Level M, K.toSubgroup ≤ H.toSubgroup ∧ fixedVectorSplitting.{0,0} K.1 := by
  have hG := M.D.reductive
  obtain ⟨S, i, ν, hi, hν⟩ := RationalPointFamily.exists_maximalSplitTorus_genericCocharacter hG
  have := hi.isSplitSubtorus.mono
  obtain ⟨D, x, _, _, _, -, -, -, -, -, hprops, -, hIw, -, -, -, B, hB, hBJ⟩ :=
    jointSpecialCompactBasisExistence F M.G hG S i hi ν hν
  obtain ⟨K, hKB, hKH⟩ := hB.2.mem_iff.mp H.1.mem_nhds_one
  obtain ⟨hKK₀, hnormal, hopen, hcompact⟩ := hB.1 K hKB
  let Ko : OpenSubgroup (rationalPoints M.G) := ⟨K, hopen⟩
  have hstandard : ∀ J ⊆ simpleRelativeRoots i ν, ∃ zeta, IsStandardCocharacter i ν J zeta :=
    fun J hJ => (standardCocharacter F M.G hG S i hi ν hν J hJ).1
  have hIwasawa := exists_standard_minimal_factorization hG i hi ν hν
    (D.specialCompactSubgroup x) hIw.2.2.1
  refine ⟨⟨Ko, hcompact⟩, hKH, standardFixedVectorSplitting_of_generation_noetherian
    standardFixedVectorSubquotientGeneration RepresentedParabolic.smoothRepNoetherianCategory
    F M.G hG S i hi ν hν hstandard (D.specialCompactSubgroup x) hprops.2.1.1
    hIwasawa Ko hcompact hKK₀ (le_normalizer_of_subgroupOf_normal hKK₀ hnormal) ?_⟩
  intro J hJ
  obtain ⟨-, A, q, hA, hmem⟩ := hBJ J hJ
  exact ⟨A, q, hA, hmem K hKB⟩

open Langlands.AlgebraicGeometry.PointTopology in
private theorem averagingLevel (K : Level M) :
    ∃ U : Level M, U.toSubgroup ≤ K.toSubgroup ∧
      ∀ y ∈ U.toSubgroup, ∃ k ∈ K.toSubgroup, M.D.ω k = 1 ∧
        (rationalPoints.map M.α.hom k)⁻¹ = y := by
  let := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  let θ := rationalPoints.mapEquiv M.α
  have hθ : Continuous θ.symm := continuous_rationalPointMap F M.α.inv.hom.hom
  have hker := isOpen_ker_of_continuous_complex_character M.D.ω
    (Units.isEmbedding_val₀.continuous_iff.mpr M.D.continuous)
  have ho := K.1.isOpen.inter ((K.1.isOpen.inter hker).preimage hθ)
  have h1 : (1 : rationalPoints M.G) ∈ (K.1 : Set _) ∩
      θ.symm ⁻¹' ((K.1 : Set _) ∩ M.D.ω.ker) :=
    ⟨K.1.one_mem, by rw [Set.mem_preimage, map_one]; exact ⟨K.1.one_mem, M.D.ω.ker.one_mem⟩⟩
  obtain ⟨U, hc, hu⟩ := Jacquet.exists_isCompact_openSubgroup_subset (ho.mem_nhds h1)
  refine ⟨⟨U, hc⟩, fun _ h => (hu h).1, fun y hy => ?_⟩
  have h := (hu (U.inv_mem hy)).2
  exact ⟨θ.symm y⁻¹, h.1, h.2, by change (θ (θ.symm y⁻¹))⁻¹ = y; rw [θ.apply_symm_apply, inv_inv]⟩

/-- The generated part represents the original vector under all maps to
irreducibles with a nonzero fixed vector, even in a larger universe. -/
private theorem project {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : CompactOpenSubgroup G) (hs : fixedVectorSplitting.{0,0} K.1)
    (V : SmoothRep.{0,0,0} ℂ G) (v : V) :
    ∃ s ∈ fixedSpan V.representation K.toSubgroup,
      ∀ W : SmoothRep.{0,0,u} ℂ G, W.IsIrreducible →
      ¬(∀ w ∈ fixedVectors W.representation K.toSubgroup, w = 0) →
      ∀ Φ : V.representation.IntertwiningMap W.representation, Φ s = Φ v := by
  obtain ⟨S, T, hS, hT, hST⟩ := hs V
  have hv : v ∈ S.toSubmodule ⊔ T.toSubmodule := by
    rw [← Subrepresentation.toSubmodule_sup, hST]
    trivial
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
  let i : S.toRepresentation.IntertwiningMap V.representation :=
    ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  refine ⟨s, fixedVectorGenerated_image_le K.toSubgroup (W := V) hS i _
    (fun _ hw => mem_translateSpan_of_mem _ (map_mem_fixedVectors i hw)) ⟨s, hs⟩, ?_⟩
  intro W hW hw Φ
  let j : T.toRepresentation.IntertwiningMap V.representation :=
    ⟨T.toSubmodule.subtype, fun _ => rfl⟩
  let q := Φ.comp j
  have : W.representation.IsIrreducible := hW
  rcases Representation.IsIrreducible.surjective_or_eq_zero q with hq | hq
  · exfalso
    apply hw
    intro w hw'
    obtain ⟨b, hb⟩ := Compact.fixedVectorSurjectivity G _ _ _ _
      (SmoothRep.subrepresentation V T).isSmooth W.isSmooth K.1 K.2 q hq ⟨w, hw'⟩
    have hb0 : b.val = 0 := hT.le b.property
    have e : q b.val = w := congrArg Subtype.val hb
    rw [← e, hb0]
    exact map_zero q
  · have ht0 : Φ t = 0 := by
      change q ⟨t, ht⟩ = 0
      rw [hq]
      rfl
    rw [map_add, ht0, add_zero]

private def evaluation (τ : TemperedOmega.{u} M) (v : τ.π) :
    (leftTests (G := rationalPoints M.G)).IntertwiningMap τ.π.representation where
  toLinearMap := (Hecke.integratedAction M.D.dg τ.π.representation τ.π.isSmooth).flip v
  isIntertwining' a := by
    apply LinearMap.ext
    intro f
    exact Hecke.integratedAction_leftTranslate M.D.dg τ.π.representation τ.π.isSmooth a f v

private theorem projectedTests (K : Level M) (hs : fixedVectorSplitting.{0,0} K.1)
    (f : Tests M) : ∃ s ∈ fixedSpan leftTests K.toSubgroup,
      ∀ τ : TemperedOmega.{u} M, τ.π.IsIrreducible → ¬NoFixed M K τ → τ.trace s = τ.trace f := by
  let := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  let V := SmoothRep.of (leftTests (G := rationalPoints M.G)) Hecke.Homomorphism.isSmooth_leftTests
  obtain ⟨s, hs, he⟩ := project.{u} K hs V f
  refine ⟨s, hs, fun τ hi hv => ?_⟩
  have heq : Character.finiteRankIntegratedAction M.D.dg τ.π.representation τ.admissible s =
      Character.finiteRankIntegratedAction M.D.dg τ.π.representation τ.admissible f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact he τ.π hi hv (evaluation τ v)
  unfold TemperedOmega.trace
  erw [BaseChange.twistedDistribution_apply, heq]
  rfl

private theorem trace_zero (K : Level M) (τ : TemperedOmega.{u} M) (h : NoFixed M K τ)
    (f : Tests M) (hf : f ∈ fixedVectors leftTests K.toSubgroup) : τ.trace f = 0 := by
  have heq : Character.finiteRankIntegratedAction M.D.dg τ.π.representation τ.admissible f = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact h _ (map_mem_fixedVectors (evaluation τ v) hf)
  unfold TemperedOmega.trace
  erw [BaseChange.twistedDistribution_apply, heq]
  exact (FiniteRankEnd.trace : _ →ₗ[ℂ] ℂ).map_zero

private theorem move (τ : TemperedOmega.{u} M) (a : rationalPoints M.G) (f : Tests M) :
    τ.trace (rightTests (rationalPoints.map M.α.hom a)⁻¹ f) =
      (M.D.ω a : ℂ) * τ.trace (leftTests a f) := by
  rw [← τ.trace_pullback]
  congr 1
  apply Hecke.TestFunction.ext
  intro y
  rw [rightTests_apply]
  change f (y * (rationalPoints.map M.α.hom a)⁻¹) =
    f (a⁻¹ * (a * y * (rationalPoints.map M.α.hom a)⁻¹))
  rw [mul_assoc, inv_mul_cancel_left]

set_option maxHeartbeats 800000 in
/-- On traces, every left translate of a left fixed test can be replaced by
another left fixed test. -/
private theorem moveSpan (K : Level M) (s : Tests M) (hs : s ∈ (fixedSpan leftTests K.toSubgroup).toSubmodule) :
    ∃ p ∈ fixedVectors leftTests K.toSubgroup, ∀ τ : TemperedOmega.{u} M, τ.trace p = τ.trace s := by
  induction hs using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, w, hw, rfl⟩ := ht
    refine ⟨(M.D.ω a : ℂ)⁻¹ • rightTests (rationalPoints.map M.α.hom a)⁻¹ w,
      Submodule.smul_mem _ _ ?_, fun τ => ?_⟩
    · intro k
      change leftTests k.val (rightTests _ w) = _
      have hk : leftTests k.val w = w := hw k
      rw [leftTests_rightTests, hk]
    · rw [map_smul, smul_eq_mul, move, inv_mul_cancel_left₀ (M.D.ω a).ne_zero]
  | zero => exact ⟨0, zero_mem _, fun _ => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, hp, he⟩ := ha
    obtain ⟨q, hq, he'⟩ := hb
    exact ⟨p + q, add_mem hp hq, fun τ => by rw [map_add, map_add, he, he']⟩
  | smul c t _ ht =>
    obtain ⟨p, hp, he⟩ := ht
    exact ⟨c • p, Submodule.smul_mem _ _ hp, fun τ => by rw [map_smul, map_smul, he]⟩

set_option maxHeartbeats 800000 in
private theorem average (K U : Level M) (hUK : U.toSubgroup ≤ K.toSubgroup)
    (hu : ∀ y ∈ U.toSubgroup, ∃ k ∈ K.toSubgroup, M.D.ω k = 1 ∧
      (rationalPoints.map M.α.hom k)⁻¹ = y)
    (p : Tests M) (hp : p ∈ fixedVectors leftTests K.toSubgroup) :
    ∃ g : Tests M, IsBiInvariant U.toSubgroup g ∧
      ∀ τ : TemperedOmega.{u} M, τ.trace g = τ.trace p := by
  let := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  have hr : IsSmooth (rightTests (G := rationalPoints M.G)) := Hecke.Homomorphism.isSmooth_rightTests
  let g := Compact.averageMap rightTests hr U.1 U.2 p
  have hl (k : rationalPoints M.G) (hk : k ∈ K.toSubgroup) : leftTests k p = p := hp ⟨k, hk⟩
  refine ⟨g, ?_, ?_⟩
  · intro a ha b hb y
    let L : (rightTests (G := rationalPoints M.G)).IntertwiningMap rightTests :=
      ⟨leftTests a⁻¹, fun x => LinearMap.ext (leftTests_rightTests a⁻¹ x)⟩
    have he : leftTests a⁻¹ g = g := by
      have hc := LinearMap.congr_fun (Compact.averageMap_commute rightTests rightTests hr hr
        U.1 U.2 L) p
      change leftTests a⁻¹ g = Compact.averageMap rightTests hr U.1 U.2 (leftTests a⁻¹ p) at hc
      rw [hc, hl _ (K.toSubgroup.inv_mem (hUK ha))]
    have he' : rightTests b g = g :=
      Compact.averageMap_mem_fixedVectors rightTests hr U.1 U.2 p ⟨b, hb⟩
    calc
      _ = rightTests b g (a * y) := (rightTests_apply b g (a * y)).symm
      _ = leftTests a⁻¹ g y := by rw [he', leftTests_apply, inv_inv]
      _ = g y := by rw [he]
  · intro τ
    apply map_averageMap_of_forall_eq rightTests hr U.1 U.2 τ.trace p (τ.trace p)
    intro y
    obtain ⟨k, hk, hω, he⟩ := hu y.val y.property
    rw [← he, move, hω, Units.val_one, one_mul, hl k hk]

private theorem descend [CharZero F] (hM : AdmissibleCharacter M)
    (H K : Level M) (hKH : K.toSubgroup ≤ H.toSubgroup) (f g : Tests M)
    (he : ∀ τ : TemperedOmega.{u} M, τ.π.IsIrreducible → ¬NoFixed M K τ → τ.trace g = τ.trace f)
    (hz : ∀ τ : TemperedOmega.{u} M, NoFixed M K τ → τ.trace g = 0)
    (τ : TemperedOmega.{u} M) : ∃ x ∈ visible.{u} M K,
      τ.trace - x ∈ blind.{u} M H ∧ τ.trace g = x f := by
  have h := Generation.irreducibleSpan hM τ
  generalize τ.trace = t at h ⊢
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨σ, hi, rfl⟩ := ht
    by_cases hσ : NoFixed M K σ
    · have hH : NoFixed M H σ := fun v hv => hσ v fun k => hv ⟨k.val, hKH k.property⟩
      refine ⟨0, zero_mem _, ?_, hz σ hσ⟩
      rw [sub_zero]
      exact Submodule.subset_span ⟨σ, hH, rfl⟩
    · exact ⟨σ.trace, Submodule.subset_span ⟨σ, hi, hσ, rfl⟩, by rw [sub_self]; exact zero_mem _,
        he σ hi hσ⟩
  | zero => exact ⟨0, zero_mem _, sub_mem (zero_mem _) (zero_mem _), rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, ha, ex⟩ := ha
    obtain ⟨y, hy, hb, ey⟩ := hb
    refine ⟨x + y, add_mem hx hy, ?_, by rw [LinearMap.add_apply, LinearMap.add_apply, ex, ey]⟩
    rw [add_sub_add_comm]
    exact add_mem ha hb
  | smul c t _ ht =>
    obtain ⟨x, hx, ht, ex⟩ := ht
    refine ⟨c • x, Submodule.smul_mem _ _ hx, ?_, ?_⟩
    · rw [← smul_sub]
      exact Submodule.smul_mem _ _ ht
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, ex]

end Corner

open Corner in
/-- Compress all tests to one bi-invariance level while retaining the
visible twisted traces modulo traces without fixed vectors at the given level. -/
theorem corner : CornerStatement.{u} := by
  intro F _ _ _ _ _ M hM H
  obtain ⟨K, hKH, hs⟩ := splittingLevel H
  obtain ⟨U, hUK, hu⟩ := averagingLevel K
  refine ⟨K, U, fun f => ?_⟩
  obtain ⟨s, hs, hsf⟩ := projectedTests.{u} K hs f
  obtain ⟨p, hp, hps⟩ := moveSpan.{u} K s hs
  obtain ⟨g, hg, hgp⟩ := average.{u} K U hUK hu p hp
  refine ⟨g, hg, descend hM H K hKH f g ?_ ?_⟩
  · exact fun τ hi hv => (hgp τ).trans ((hps τ).trans (hsf τ hi hv))
  · exact fun τ hn => (hgp τ).trans (trace_zero K τ hn p hp)

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
