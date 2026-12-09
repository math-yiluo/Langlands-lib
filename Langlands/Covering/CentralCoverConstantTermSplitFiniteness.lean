import Langlands.Covering.CentralCoverConstantTermSummandExponents
import Langlands.Covering.CentralCoverLeviCenterAnnihilation
import Langlands.Covering.CentralCoverLeviCenterOrbit
import Langlands.Covering.CentralCoverPowerSplitting
import Langlands.Global.AdelicConstantTermSplitFinitenessReduction
import Langlands.Global.AdelicEisensteinParabolicRangeTransport
import Langlands.Global.PositiveRealTorusCurve

/-! # Split-component finiteness of covering constant terms -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory NumberField
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical CategoryTheory.MonObj ContDiff Manifold NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions

/-- A cofinite Levi ideal for the left increments of a smooth covering function
gives finite-dimensionality under all lifts of the positive split component. -/
def CoverPositiveLeviTranslationsStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffine M.X.left]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.toGrp.X.left]
    (j : M ⟶ G) [IsClosedImmersion j.hom.hom.left] (τ : T.toGrp ⟶ M) (i : T.toGrp ⟶ G),
    τ ≫ j = i → IsSplitTorus T.toGrp → IsConnectedReductive M →
    ∀ (d m : ℕ) (hG : SmoothOfRelativeDimension d G.X.hom)
    (hM : SmoothOfRelativeDimension m M.X.hom) (hcG : AdelicDifferentialCommutator F G hG)
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (hπ : IsFiniteCentralCovering π)
    (φ : E → ℂ) (hφ : IsSmoothFunction π φ) (I : Ideal (AdelicEnvelopingCenter F M hM)),
    Module.Finite ℂ (AdelicEnvelopingCenter F M hM ⧸ I.restrictScalars ℂ) →
    (∀ z ∈ I, coverLeviCenterOrbit hM hcG j hπ hφ z = 0) →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : (positiveCentralTorusPoints T i j).comap π =>
      fun b : E => φ (x.val * b)))

set_option maxHeartbeats 1500000 in
theorem coverPositiveLeviTranslations : CoverPositiveLeviTranslationsStatement.{u, v} := by
  intro F _ _ G M _ _ T _ j _ τ i hτ hT hMr d m hG hM hcG E _ _ _ π hπ φ hφ I hI hAnn
  obtain ⟨lift, ⟨hLift, hLiftπ⟩, _⟩ := positiveRealTorusLift F G T i hT E π hπ
  obtain ⟨D, hD, ⟨e⟩⟩ := hT
  let : Fintype D := Fintype.ofFinite D
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F M hM
  let P := LinearMap.range (coverLeviCenterOrbit hM hcG j hπ hφ)
  obtain ⟨hP, hFlow⟩ :=
    coverLeviCenterOrbit_finite F G M j d m hG hM hcG hMr E π hπ φ hφ I hI hAnn
  let : FiniteDimensional ℂ P := hP
  let f : P := ⟨φ, ⟨1, funext (coverLeviCenterOrbit_apply_one hM hcG j hπ hφ)⟩⟩
  let tr (k : π.ker) := LinearMap.funLeft ℂ ℂ (fun b : E => k.val * b)
  let W := ⨆ k : π.ker, P.map (tr k)
  let : Finite π.ker := hπ.finite_ker.to_subtype
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_iSup _
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨⟨a, ha, hax⟩, hCent⟩ := Subgroup.mem_inf.mp x.property
  have haD : a ∈ PositiveRealTorus.subgroup F D T e :=
    (subgroup_eq_intrinsicSubgroup F D T e).ge ha
  obtain ⟨units, hUnits⟩ := (mem_subgroup_iff F D T e a).mp haD
  let v (k : D) := Real.log ((units k : ℝ≥0) : ℝ)
  let s (t : ℝ) : E := lift (expCurve T e v t)
  let curve := archimedeanExpCurve T e τ v
  have hs : Continuous s := hLift.comp (continuous_expCurve T e v)
  have hs0 : s 0 = 1 := by simp only [s, expCurve_zero, map_one]
  have hsAdd (t u : ℝ) : s (t + u) = s t * s u := by simp only [s, expCurve_add, map_mul]
  have hsπ (t : ℝ) : π (s t) =
      ofInfinite F G (M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) (curve t)) := by
    change π (lift (expCurve T e v t)) = _
    rw [hLiftπ, ← hτ, map_comp_apply_of_hom, map_expCurve_eq_ofInfinite, map_ofInfinite]
  have hsEnd : π (s 1) = π x.val := by
    change π (lift (expCurve T e v 1)) = π x.val
    rw [hLiftπ, expCurve_one_log, hUnits]
    exact hax
  let A := CommAlgCat.of F (InfiniteAdeleRing F)
  let : T2Space (↑A) := inferInstanceAs (T2Space ((w : NumberField.InfinitePlace F) → w.Completion))
  have hMInj : Function.Injective (M.affinePointsTarget j A) :=
    (isClosedEmbedding_affinePointsTarget M G A j).injective
  have hAInj : Function.Injective (ofInfinite F G) := fun _ _ he => by
    simpa only [infinite_ofInfinite] using congrArg (infinite F G) he
  have hCentral (b : InfiniteAdelicGroupPoints F M) : Commute (curve 1) b := by
    change curve 1 * b = b * curve 1
    apply hMInj
    apply hAInj
    rw [map_mul, map_mul, map_mul, map_mul, ← hsπ 1, hsEnd, ← map_ofInfinite]
    exact ((Subgroup.mem_centralizer_iff.mp hCent) (map F M G j (ofInfinite F M b)) ⟨_, rfl⟩).symm
  obtain ⟨hSmooth, hEvery⟩ := positiveRealTorusCentralCurve F D T e M τ m hM hMr v
  have hMoved : (fun b => φ (s 1 * b)) ∈ P :=
    hFlow curve hSmooth (archimedeanExpCurve_zero T e τ v) (archimedeanExpCurve_add T e τ v)
      (hEvery hCentral) s hs hs0 hsAdd hsπ f 1
  let k : π.ker := ⟨(s 1)⁻¹ * x.val, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hsEnd, inv_mul_cancel]⟩
  apply (le_iSup (fun k : π.ker => P.map (tr k)) k)
  refine ⟨_, hMoved, funext fun b => ?_⟩
  change φ (s 1 * (k.val * b)) = φ (x.val * b)
  exact congrArg φ (by dsimp only [k]; group)

section RationalInvariance

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  (p : P ⟶ G) (iU : U ⟶ P) (l : M ⟶ P)
  {E : Type v} [Group E] [TopologicalSpace E] {π : E →* AdelicGroupPoints F G}
  (σ : rationalSubgroup F G →* E) (jU : parabolicUnipotentImage F p iU →* E)

private theorem rationalImage_mem_parabolicCoverSubgroup
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    (g : rationalSubgroup F G) (hg : g.val ∈ rationalImage F p) :
    σ g ∈ parabolicCoverSubgroup σ iU l jU := by
  let : IsIso (subgroupMultiplication l iU) := hl.isIso_subgroupMultiplication_of_radical hU
  obtain ⟨y, hy⟩ := hg
  let m : RationalGroupPoints F M := y ≫ inv (subgroupMultiplication l iU) ≫ fst M.X U.X
  let u : RationalGroupPoints F U := y ≫ inv (subgroupMultiplication l iU) ≫ snd M.X U.X
  have hDecomp : y = lift m u ≫ subgroupMultiplication l iU := by
    dsimp only [m, u]
    rw [← Category.assoc y _ (fst M.X U.X), ← Category.assoc y _ (snd M.X U.X),
      lift_comp_fst_snd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [comp_subgroupMultiplication] at hDecomp
  let aM : rationalSubgroup F G := ⟨map F M G (l ≫ p) (rational F M m),
    rationalImage_le_rationalSubgroup (l ≫ p) ⟨m, rfl⟩⟩
  let aU : parabolicUnipotentImage F p iU := ⟨map F U G (iU ≫ p) (rational F U u), ⟨_, rfl⟩⟩
  have hrU : aU.val ∈ rationalSubgroup F G :=
    rationalImage_le_rationalSubgroup (iU ≫ p) ⟨u, rfl⟩
  have hMul : g = aM * (⟨aU.val, hrU⟩ : rationalSubgroup F G) := by
    apply Subtype.ext
    rw [← hy, hDecomp]
    change map F P G p (rational F P (M.affinePointsTarget l (CommAlgCat.of F F) m *
      U.affinePointsTarget iU (CommAlgCat.of F F) u)) = aM.val * aU.val
    rw [map_mul, map_mul, map_rational_affinePointsTarget, map_rational_affinePointsTarget]
  rw [hMul, map_mul, ← hjU.rational aU hrU]
  apply Subgroup.mul_mem
  · apply Subgroup.mem_sup_right
    exact ⟨aM, ⟨m, rfl⟩, rfl⟩
  · apply Subgroup.mem_sup_left
    exact ⟨aU, rfl⟩

end RationalInvariance

/-- The constant term on a finite central covering is finite under translates
by the preimage of the positive split component. -/
theorem coverConstantTermSplitComponentFiniteness :
    CoverConstantTermSplitComponentFinitenessStatement.{u, v} := by
  intro F _ _ G P M U P' M' U' T _ _ _ _ _ _ p _ iU l p' _ iU' l' _ i τ hG hp hU hl hp' hU' hl'
    hT hτ hle E _ _ _ π σ hπ hσ Ua Ua' jU jU' hjU hjU' K hK hK' N d rho hsmooth hcalc φ hrho hφ
  have hMr := hl'.isConnectedReductive
  let : IsAffineHom M'.X.hom := hMr.isAffineHom
  let : IsAffine M'.X.left := isAffine_of_isAffineHom M'.X.hom
  let : IsAffineHom T.toGrp.X.hom := hT.1.1.isAffineHom
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  let : IsClosedImmersion l'.hom.hom.left := hl'.isClosedSubgroup
  let : IsClosedImmersion (l' ≫ p').hom.hom.left := by
    change IsClosedImmersion (l'.hom.hom.left ≫ p'.hom.hom.left)
    infer_instance
  let hM := hMr.smoothDimension_spec
  let Γ := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (iU' ≫ p'))
  have hR (a : Γ) : (a.val : AdelicGroupPoints F G) ∈ rationalImage F (iU' ≫ p') :=
    (mem_rationalSubgroup_range_iff (iU' ≫ p') a.val).mp a.property
  obtain ⟨hInv, hSm, _, hZ, _⟩ := hφ
  have hφR (a : Γ) (b : E) : φ (jU' a.val * b) = φ b := by
    have ha := rationalImage_le_rationalSubgroup _ (hR a)
    rw [hjU'.rational a.val ha]
    exact hInv _ (rationalImage_mem_parabolicCoverSubgroup p iU l σ jU hjU hU hl ⟨_, ha⟩
      (rationalImage_le_of_range_le p' p hle (rationalImage_comp_le iU' p' (hR a)))) b
  have hCompact := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iU' ≫ p')
    hU'.1.smooth hU'.1.connectedSpace hU'.1.isUnipotent
  obtain ⟨hct, I, hI, hAnn⟩ := coverConstantTerm_leviCenterAnnihilation p' iU' l' hG hp' hU' hl'
    (hl'.isIso_subgroupMultiplication_of_radical hU') hCompact hsmooth hM hcalc hπ jU'
    hjU'.continuous hjU'.lift hSm hZ hφR
  exact coverPositiveLeviTranslations F G M' T (l' ≫ p') τ i hτ hT.1.1 hMr _ _
    hsmooth hM hcalc E π hπ _ hct I hI (fun z hz => funext (hAnn z hz))

end Langlands.Covering.CentralCover
