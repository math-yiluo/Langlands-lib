import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy
import Langlands.Covering.KazhdanPatterson.KPCoverBorelInducedLaw

/-! # Matrix regularity and rational diagonal invariance of Borel cover functions -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter NumberField Topology
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E]
  [TopologicalSpace E]

local notation "G" => groupScheme (Fin r) (CommRingCat.of K)

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin r) (CommRingCat.of K)

/-- For a cover of the group-scheme points of `GL_r`, the smoothness condition in the
matrix presentation consists of continuity, archimedean smoothness and finite level. -/
theorem isSmoothFunction_generalLinear_iff (π : E →* AdelicGroupPoints K G) (f : E → ℂ) :
    IsSmoothFunction π f ↔ Continuous f ∧ IsArchimedeanSmooth (generalLinearMatrixProjection π) f ∧
      HasFiniteLevel (generalLinearMatrixProjection π) f := by
  constructor
  · rintro ⟨hc, hs, L, hL, hr⟩
    refine ⟨hc, fun g => ?_, ?_⟩
    · obtain ⟨h, hh⟩ := hs g
      exact ⟨GeneralLinearGroupPoints.plotSmoothGeneralLinearEquiv K r h,
        (isArchimedeanSlice_generalLinear_iff π g h.val).mp hh⟩
    · obtain ⟨V, hV, hVL⟩ := hL.2
      filter_upwards [hV] with y hy hfin g
      refine hr y (hVL y hy ?_) g
      apply (GeneralLinearGroupPoints.infiniteHomeomorph K r).injective
      rw [GeneralLinearGroupPoints.infiniteHomeomorph_infinite, map_one]
      exact hfin
  · exact fun ⟨hc, hs, hl⟩ => isSmoothFunction_of_generalLinear π hc hs hl

end Langlands.Covering.CentralCover

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "G" => kpLinearScheme K r
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "lStd" => StandardParabolicFamily.l (family K r) (kpBorelIndex K r)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

omit [NeZero n] in
/-- The rational Levi lift of the standard Borel in scheme points is the image under
the rational splitting of the diagonal matrices over `K`. -/
theorem kpBorelRationalLeviLift_eq_diagonal_range :
    ((parabolicLeviRationalImage K pStd lStd).subgroupOf (rationalSubgroup K G)).map
        (kpCoverRationalLift D σ) = (σ.comp (diagonalMatrixUnits K)).range := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (x : AdelicGroupPoints K G) ∈ parabolicLeviRationalImage K pStd lStd at hx
    obtain ⟨m, hm⟩ := hx
    let y := affinePointsTarget _ (lStd ≫ pStd) (CommAlgCat.of K K) m
    have hy : rational K G y = x :=
      (DFunLike.congr_fun (rational_naturality K _ (lStd ≫ pStd)) m).trans hm
    have hlevi : GeneralLinearGroupPoints.rationalEquiv K r y ∈ (BlockShape.singletons r).leviSubgroup K :=
      (mem_range_l_comp_p_blockIndex_iff (BlockShape.singletons r) (CommAlgCat.of K K) y).mp ⟨m, rfl⟩
    obtain ⟨t, ht⟩ :=
      Langlands.GeneralLinear.exists_diagonal_of_mem_singletons_leviSubgroup K hlevi
    have hxmat : RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r x =
        GeneralLinearGroupPoints.rationalEquiv K r y := by
      apply AdelicGL.rational_injective K r
      rw [RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv, ← hy,
        GeneralLinearGroupPoints.adelicEquiv_rational]
    have htmat : GeneralLinearGroupPoints.rationalEquiv K r y = diagonalMatrixUnits K t :=
      Units.ext (ht.trans (diagonalMatrixUnits_val t).symm)
    refine ⟨t, ?_⟩
    change σ (diagonalMatrixUnits K t) = σ (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r x)
    rw [hxmat, htmat]
  · rintro ⟨t, rfl⟩
    let y := (GeneralLinearGroupPoints.rationalEquiv K r).symm (diagonalMatrixUnits K t)
    let x : rationalSubgroup K G := ⟨rational K G y, ⟨y, rfl⟩⟩
    have hy : GeneralLinearGroupPoints.rationalEquiv K r y = diagonalMatrixUnits K t :=
      (GeneralLinearGroupPoints.rationalEquiv K r).apply_symm_apply _
    have hlevi : GeneralLinearGroupPoints.rationalEquiv K r y ∈ (BlockShape.singletons r).leviSubgroup K := by
      rw [hy]
      exact Langlands.GeneralLinear.mem_singletons_leviSubgroup_of_diagonal K (diagonalMatrixUnits_val t)
    obtain ⟨m, hm⟩ :=
      (mem_range_l_comp_p_blockIndex_iff (BlockShape.singletons r) (CommAlgCat.of K K) y).mpr hlevi
    refine ⟨x, ⟨m, ?_⟩, ?_⟩
    · exact (DFunLike.congr_fun (rational_naturality K _ (lStd ≫ pStd)) m).symm.trans
        (congrArg (rational K G) hm)
    · change σ (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r x) = σ (diagonalMatrixUnits K t)
      apply congrArg σ
      apply AdelicGL.rational_injective K r
      rw [RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv,
        show (x : AdelicGroupPoints K G) = rational K G y from rfl,
        GeneralLinearGroupPoints.adelicEquiv_rational, hy]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]

/-- Continuous functions smooth in the archimedean directions, of finite level and left
invariant under the rational diagonal lift. -/
def kpBorelSmoothRationalInvariantFunctions : Submodule ℂ (E → ℂ) :=
  letI := D.adelicTopology
  let V : Submodule ℂ (E → ℂ) :=
    { carrier := {f | Continuous f ∧ IsArchimedeanSmooth p f ∧ HasFiniteLevel p f}
      zero_mem' := ⟨continuous_const, isArchimedeanSmooth_zero («p» := p), hasFiniteLevel_zero («p» := p)⟩
      add_mem' := fun ⟨hc, hs, hl⟩ ⟨hc', hs', hl'⟩ => ⟨hc.add hc', hs.add hs', hl.add hl'⟩
      smul_mem' := fun z _ ⟨hc, hs, hl⟩ => ⟨hc.const_smul z, hs.smul z, hl.smul z⟩ }
  V ⊓ rationalTorusInvariantFunctions σ

theorem mem_kpBorelSmoothRationalInvariantFunctions {f : E → ℂ} (hpowers : ∀ a : A, a ^ n = 1)
    (hleft : IsLeftInvariantUnder (kpStandardBorelCoverSubgroup D σ hpowers) f)
    (hs : letI := D.adelicTopology; IsSmoothFunction (kpCoverProjection D) f) :
    f ∈ kpBorelSmoothRationalInvariantFunctions D σ := by
  let := D.adelicTopology
  have hf := (isSmoothFunction_generalLinear_iff (kpCoverProjection D) f).mp hs
  rw [generalLinearMatrixProjection_kpCoverProjection] at hf
  refine ⟨hf, (mem_rationalTorusInvariantFunctions σ f).mpr fun t g => hleft _ ?_ g⟩
  unfold kpStandardBorelCoverSubgroup parabolicCoverSubgroup
  apply Subgroup.mem_sup_right
  rw [kpBorelRationalLeviLift_eq_diagonal_range]
  exact ⟨t, rfl⟩

variable (c : ℤ)
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)

/-- The smooth section space is the intersection of rationally invariant smooth functions
of finite level with the Borel inducing-law subspace. -/
theorem kpEisensteinSections_eq_inf (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) :
    letI := D.adelicTopology
    kpEisensteinSections D c σ hOpen hπ hpowers hσ ω =
      kpBorelSmoothRationalInvariantFunctions D σ ⊓ borelInducedLawSubmodule p
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ)
        (kpPowerCenterPreimage D c) (kpPowerCenterPreimage_le_borelPreimage D c) ω := by
  let := D.adelicTopology
  ext f
  constructor
  · rintro ⟨⟨hc, hs, hl, hχ⟩, hrat⟩
    exact ⟨⟨⟨hc, hs, hl⟩, hrat⟩, hχ⟩
  · rintro ⟨⟨⟨hc, hs, hl⟩, hrat⟩, hχ⟩
    exact ⟨⟨hc, hs, hl, hχ⟩, hrat⟩

end Langlands.KazhdanPatterson
