import Langlands.Covering.KazhdanPatterson.KPCoverBorelHalfModulus
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSectionTransport
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering

/-! # Smooth sections for the rational power-center subgroup -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter NumberField Topology
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (inl projection)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "G" => kpLinearScheme K r
local notation "fam" => family K r
local notation "J" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "L" => StandardParabolicFamily.M (family K r) (kpBorelIndex K r)
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "lStd" => StandardParabolicFamily.l (family K r) (kpBorelIndex K r)
local notation "uStd" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "hK" => isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

omit [NumberField K] in
/-- The Levi of the standard Borel is a split torus. -/
theorem isSplitTorus_kpBorelLevi : IsSplitTorus L := by
  let F := family K r
  let J₀ : StandardIndex K G F.i F.ν := ⟨∅, Set.empty_subset _⟩
  have hJ : J = J₀ := Subtype.ext (kpBorelIndex_val K r)
  let e := Standard.splitMinimalLeviIso F.i F.ν F.connectedReductive F.maximalSplit
    F.generic (isMaximalTorus_diagonalTorus (n := Fin r) K)
  change IsSplitTorus (F.M J)
  rw [hJ]
  exact IsSplitTorus.of_iso e.symm F.maximalSplit.isSplitSubtorus.1

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "π" => kpCoverProjection D
local notation "H" => kpRationalPowerCenterSubgroup D c σ
local notation "M" => kpPowerCenterPreimage D c

set_option maxHeartbeats 1300000 in
/-- The preimage of the standard Borel Levi in the scheme presentation is the
preimage of the diagonal torus in the matrix presentation. -/
theorem kpBorelLeviPreimage_eq_kpAdelicTorusPreimage :
    ((map K L G (lStd ≫ pStd)).toMonoidHom.range).comap π = kpAdelicTorusPreimage D := by
  ext x
  change π x ∈ (SubgroupFunctor.range (lStd ≫ pStd)).carrier _ ↔
    p x ∈ (diagonalMatrixUnits (Adeles K)).range
  rw [mem_range_l_comp_p_blockIndex_iff (BlockShape.singletons r) (CommAlgCat.of K (Adeles K)) (π x)]
  have he : affinePointsEquiv (Fin r) (CommRingCat.of K) (CommAlgCat.of K (Adeles K)) (π x) = p x :=
    (GeneralLinearGroupPoints.adelicEquiv K r).apply_symm_apply (p x)
  rw [he]
  change p x ∈ (BlockShape.singletons r).leviSubgroup (Adeles K) ↔ _
  constructor
  · intro hx
    let a (i : Fin r) : Adeles K := (p x).val i i
    have hdiag : (p x).val = Matrix.diagonal a := by
      obtain ⟨m, hm⟩ := hx
      ext i j
      by_cases hij : i = j
      · subst j
        exact (Matrix.diagonal_apply_eq a i).symm
      · rw [Matrix.diagonal_apply_ne _ hij, ← hm]
        have hm₀ := (BlockShape.singletons r).leviEmbedding_apply_ne (Adeles K) m
          (i := i) (j := j) 0 0 hij
        rwa [BlockShape.singletons_index, BlockShape.singletons_index] at hm₀
    have hu : IsUnit (Matrix.diagonal a) := hdiag ▸ (p x).isUnit
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff] at hu
    let t (i : Fin r) : Ideles K := (hu i).unit
    refine ⟨t, Units.ext ?_⟩
    rw [diagonalMatrixUnits_val, hdiag]
    exact congrArg Matrix.diagonal (funext fun i => (hu i).unit_spec)
  · rintro ⟨t, ht⟩
    rw [← ht]
    exact ⟨BlockShape.singletonLevi (Adeles K) t, Units.ext
      ((BlockShape.leviEmbedding_singletonLevi_val (Adeles K) t).trans (diagonalMatrixUnits_val t).symm)⟩

theorem ker_kpCoverProjection_le_kpRationalPowerCenterSubgroup : (π).ker ≤ H := by
  intro x hx
  rw [(kpCoverProjection_eq_one_iff D x).mp hx]
  exact Subgroup.mem_sup_right (inl_mem_kpPowerCenterPreimage D c x.left)

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]

/-- Faithfulness on the coefficient group gives faithfulness of the rational
extension on the kernel of the scheme cover projection. -/
theorem kpRationalExtension_injOn_ker {ε : A →* ℂˣ} (hε : Function.Injective ε)
    {ω : M →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω)
    {χ : H →* ℂˣ} (hχ : IsKPRationalExtension D c σ ω χ) :
    Set.InjOn χ {x : H | (x : E) ∈ (π).ker} := by
  have heval (x : H) (hx : (x : E) ∈ (π).ker) : χ x = ε x.val.left := by
    let m : M := ⟨inl D.cocycle x.val.left, inl_mem_kpPowerCenterPreimage D c x.val.left⟩
    have he : x = (⟨m, Subgroup.mem_sup_right m.property⟩ : H) :=
      Subtype.ext ((kpCoverProjection_eq_one_iff D x.val).mp hx)
    conv_lhs => rw [he]
    exact (hχ.1 m).trans (hω.2.1 x.val.left)
  intro x hx y hy he
  have hab := hε ((heval x hx).symm.trans (he.trans (heval y hy)))
  exact Subtype.ext (((kpCoverProjection_eq_one_iff D x.val).mp hx).trans
    ((congrArg (inl D.cocycle) hab).trans ((kpCoverProjection_eq_one_iff D y.val).mp hy).symm))

variable [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)

local notation "Γ" => kpStandardBorelCoverSubgroup D σ hpowers

private theorem kpBlockUnipotentLift_mem_standardBorelCoverSubgroup
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {a b : ℕ} (h : a + b = r) (x : AdelicBlockUnipotent K a b) :
    letI := D.adelicTopology
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ).lift h x ∈ Γ := by
  let := D.adelicTopology
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hp := kpNumberFieldAdelicProjection_ker_pow_eq_one D hpowers
  let hs := kpNumberFieldAdelicProjection_surjective D
  let hn := Nat.pos_of_neZero n
  let w : AdelicGL K r := blockUnipotent h (Multiplicative.toAdd x)
  let y := (GeneralLinearGroupPoints.adelicEquiv K r).symm w
  have hw : w ∈ upperUnipotent r (Adeles K) := blockUnipotent_mem_upperUnipotent h _
  have hy : y ∈ parabolicUnipotentImage K pStd uStd := by
    change y ∈ (SubgroupFunctor.range (uStd ≫ pStd)).carrier _
    apply (mem_range_iU_comp_p_blockIndex_iff (BlockShape.singletons r) (CommAlgCat.of K (Adeles K)) y).mpr
    rw [BlockShape.singletons_unipotentSubgroup]
    change GeneralLinearGroupPoints.adelicEquiv K r y ∈ _
    rw [MulEquiv.apply_symm_apply]
    exact hw
  let z : parabolicUnipotentImage K pStd uStd := ⟨y, hy⟩
  unfold kpStandardBorelCoverSubgroup parabolicCoverSubgroup
  apply Subgroup.mem_sup_left
  refine ⟨z, ?_⟩
  let i := Subgroup.inclusion (parabolicUnipotentImage_kpBorelIndex K r).le
  have he : kpBorelUnipotentMatrices K r (i z) = ⟨w, hw⟩ := Subtype.ext
    ((GeneralLinearGroupPoints.adelicEquiv K r).apply_symm_apply w)
  change (borelUnipotentSplitting hc hp hn hs).val (kpBorelUnipotentMatrices K r (i z)) = U.lift h x
  rw [he]
  exact borelUnipotentSplitting_block hn hc hp U hs h x

variable {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)

/-- Smooth Borel cover functions induced from a character of the rational
power-center subgroup, with the half modulus computed in the scheme presentation. -/
def kpStandardBorelTorusSections (χ : H →* ℂˣ) : Set (E → ℂ) :=
  letI := D.adelicTopology
  {f | (IsLeftInvariantUnder Γ f ∧ IsSmoothFunction π f ∧
      Langlands.Covering.CentralCover.IsCenterFinite hsmooth hcalc π f ∧
      Langlands.Covering.CentralCover.HasModerateGrowth rho π f) ∧
    ∀ (x : H) (g : E),
      f (x * g) = (χ x : ℂ) * (hK).heightPower (halfModulusParameter K P) (π x) * f g}

set_option maxHeartbeats 1800000 in
/-- The scheme smooth torus sections coincide with the KP section space whenever
the torus character is the extension of the KP inducing character. -/
theorem kpStandardBorelTorusSections_eq
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (hmax : kpAdelicTorusPreimage D ⊓ Subgroup.centralizer (H : Set E) = H)
    {ε : A →* ℂˣ} {ω : M →* ℂˣ} {l : Fin r → ℝ} {χ : H →* ℂˣ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hχ : IsKPRationalExtension D c σ ω χ) :
    kpStandardBorelTorusSections D c σ hpowers rho hsmooth hcalc χ =
      (kpEisensteinSections D c σ hOpen hπ hpowers hσ ω : Set (E → ℂ)) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let U₀ := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ
  ext f
  constructor
  · rintro ⟨⟨hleft, hsmooth', _, _⟩, hH⟩
    obtain ⟨⟨hc, hs, hlvl⟩, hrat⟩ :=
      mem_kpBorelSmoothRationalInvariantFunctions D σ hpowers hleft hsmooth'
    refine ⟨⟨hc, hs, hlvl, fun m g => ?_, fun h x g => ?_⟩, hrat⟩
    · let y : H := ⟨m, Subgroup.mem_sup_right m.property⟩
      have he := hH y g
      rw [kpStandardBorel_heightPower_halfModulus_rationalPowerCenter D c σ hσ, hχ.1 m] at he
      exact he
    · exact hleft _ (kpBlockUnipotentLift_mem_standardBorelCoverSubgroup D σ
        hOpen hπ hpowers hσ h x) g
  · intro hf
    obtain ⟨hc, hs, hlvl, _⟩ := (mem_borelInducedFunctions p U₀ _ _ ω f).mp (Submodule.mem_inf.mp hf).1
    have hs' : IsArchimedeanSmooth (generalLinearMatrixProjection π) f := by
      simpa only [generalLinearMatrixProjection_kpCoverProjection] using hs
    have hlvl' : HasFiniteLevel (generalLinearMatrixProjection π) f := by
      simpa only [generalLinearMatrixProjection_kpCoverProjection] using hlvl
    refine ⟨⟨isLeftInvariantUnder_kpStandardBorelCoverSubgroup D σ hpowers hOpen hπ hσ hf,
      isSmoothFunction_of_generalLinear π hc hs' hlvl', ?_,
      kpEisensteinSection_hasCoverModerateGrowth D σ c hOpen hπ hpowers hσ rho hN hrho hω hl hf⟩,
      fun x g => ?_⟩
    · exact isCenterFinite_of_generalLinear π hsmooth hcalc
        (by simpa only [generalLinearMatrixProjection_kpCoverProjection] using
          kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ) hs'
        (by simpa only [generalLinearMatrixProjection_kpCoverProjection] using
          kpEisensteinSection_isCenterFinite D σ c hOpen hπ hpowers hσ ω hf)
    · rw [kpStandardBorel_heightPower_halfModulus_rationalPowerCenter D c σ hσ]
      exact kpRationalPowerCenter_covariance D c σ hOpen hπ hpowers hσ hmax hχ hf x g

end Langlands.KazhdanPatterson
