import Langlands.Covering.KazhdanPatterson.KPCoverBorelCoordinates
import Langlands.Global.AdelicIntertwiningInvertedRootReduction
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.AdelicEisensteinRegularityParabolicTransport
import Langlands.GroupScheme.Reductive.RootDatumWeylComparison

/-! # Regularity of diagonal Borel parameters

In diagonal coordinates the root forms are positive multiples of the corresponding differences
of exponents. Consequently the two regularity conditions each imply the other after enlarging
the threshold.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.GroupScheme.RealTorusSpace
open Langlands.Plancherel
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear (BlockShape)

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "B" => BlockShape.singletons r
local notation "J" => kpBorelIndex K r
local notation "F" => family K r
local notation "𝕜" => CommRingCat.of K
local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of K)) (ULift (Fin r))
local notation "iD" => GroupScheme.GeneralLinear.diagonalTorus (Fin r) 𝕜
local notation "Roots" => Subtype (fun p : Fin r × Fin r => Prod.fst p ≠ Prod.snd p)
local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "A" => StandardParabolicFamily.A (family K r) (kpBorelIndex K r)
local notation "Rpr" => StandardParabolicFamily.rootPresentation (family K r) (kpBorelIndex K r)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelMonoFactor (I : StandardIndex K (kpLinearScheme K r)
    (F).i (F).ν) : Mono (CommGroupScheme.groupHom ((F).f I)).hom.hom.left :=
  ((F).rootPresentation I).mono_groupHom_f

omit [NumberField K] in
private theorem borelSplitComponent : IsSplitTorus (A).toGrp :=
  ((F).isCompatible J).splitComponent.isCentralSplitTorus.1.1

omit [NumberField K] in
private theorem borelDiagonalSplit : IsSplitTorus ((F).T.toGrp) :=
  (F).maximalSplit.isSplitSubtorus.1

local notation "hA" => borelSplitComponent K r
local notation "hT" => borelDiagonalSplit K r

omit [NumberField K] in
private theorem rootDatum_root_mem_relativeRoots (p : Roots) :
    (rootDatum (Fin r) K).root p ∈ relativeRoots iD := by
  rw [relativeRoots_eq_roots, ← (isRootDatumOf_rootDatum (n := Fin r) K).2.1]
  exact Set.mem_range_self p

/-- The restriction to the Borel split component of the root attached to the ordered pair `p`. -/
def kpBorelRoot (p : Roots) : characterLattice A :=
  (F).f J ≫ (rootDatum (Fin r) K).root p

omit [NumberField K] in
private theorem kpBorel_positiveRoots (β : characterLattice 𝔻) :
    β ∈ positiveRelativeRoots (F).i (F).ν ↔
      ∃ i j : Fin r, ∃ h : i < j, β = (rootDatum (Fin r) K).root ⟨(i, j), ne_of_lt h⟩ :=
  mem_positiveRelativeRoots_diagonalTorus_iff K (F).ν
    (Langlands.Aubert.General.RationalPointFamily.GL.upperCocharacter_strictAnti K r) β

/-- The Borel radical roots are the restrictions of the roots of ordered pairs `i < j`. -/
theorem kpBorel_mem_unipotentRoots_iff (β : characterLattice A) :
    β ∈ (Rpr).unipotentRoots ↔
      ∃ i j : Fin r, ∃ h : i < j, β = kpBorelRoot K r ⟨(i, j), ne_of_lt h⟩ := by
  constructor
  · rintro ⟨_, χ, hχ, rfl⟩
    obtain ⟨i, j, h, rfl⟩ := (kpBorel_positiveRoots K r χ).mp hχ
    exact ⟨i, j, h, rfl⟩
  · rintro ⟨i, j, h, rfl⟩
    let χ := (rootDatum (Fin r) K).root ⟨(i, j), ne_of_lt h⟩
    have hχ := (kpBorel_positiveRoots K r χ).mpr ⟨i, j, h, rfl⟩
    refine ⟨fun hz => ?_, χ, hχ, rfl⟩
    have hmem := ((Rpr).restrict_positiveRoot_eq_zero_iff hχ).mp hz
    change χ ∈ AddSubmonoid.closure (J).val at hmem
    rw [kpBorelIndex_val, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot] at hmem
    exact hχ.1.1 hmem

variable [Fintype (relativeWeylGroup (family K r).i)]

/-- Half the squared length of the ambient root for the Weyl-invariant form of the standard
parabolic presentation. -/
def kpBorelRootScale (p : Roots) : ℝ :=
  let α : Vstar 𝔻 := (1 : ℝ) ⊗ₜ[ℤ] (rootDatum (Fin r) K).root p
  (F).torusForm α α / 2

omit [NumberField K] in
theorem kpBorelRootScale_pos (p : Roots) : 0 < kpBorelRootScale K r p := by
  let α : relativeRoots iD := ⟨(rootDatum (Fin r) K).root p, rootDatum_root_mem_relativeRoots K r p⟩
  let D := (isRootDatumOf_rootDatum (n := Fin r) K).relativeRootReflectionData
  exact div_pos (relativeWeylInvariantForm_pos (F).i hT (D.one_tmul_ne_zero iD α)) (by norm_num)

omit [NumberField K] [Fintype (relativeWeylGroup (family K r).i)] in
private theorem pair_restrict_blockCharacter_coroot (p : Roots) (j : Fin r) :
    pair 𝔻 ((F).torusRestrictReal J ((1 : ℝ) ⊗ₜ[ℤ] blockCharacter K B j))
      ((1 : ℝ) ⊗ₜ[ℤ] (rootDatum (Fin r) K).coroot p) =
        ((Pi.single (M := fun _ => ℤ) j 1 p.1.1 -
          Pi.single (M := fun _ => ℤ) j 1 p.1.2 : ℤ) : ℝ) := by
  change pair 𝔻 ((1 : ℝ) ⊗ₜ[ℤ] characterRestrict ((F).torus J ≫ (F).l J) (blockCharacter K B j))
    ((1 : ℝ) ⊗ₜ[ℤ] (rootDatum (Fin r) K).coroot p) = _
  rw [pair_tmul_tmul, one_mul, one_mul, latticePairing_coord,
    characterCoordEquiv_restrict_kpBorel, cocharacterCoordEquiv_rootDatum_coroot, sum_mul_rootCoord]

private theorem realRootFunctional_kpBorel_basis (p : Roots) (j : Fin r) :
    (Rpr).realRootFunctional hA hT (kpBorelRoot K r p) ((1 : ℝ) ⊗ₜ[ℤ] blockCharacter K B j) =
      kpBorelRootScale K r p *
        ((Pi.single (M := fun _ => ℤ) j 1 p.1.1 -
          Pi.single (M := fun _ => ℤ) j 1 p.1.2 : ℤ) : ℝ) := by
  let α : relativeRoots iD := ⟨(rootDatum (Fin r) K).root p, rootDatum_root_mem_relativeRoots K r p⟩
  let hD := isRootDatumOf_rootDatum (n := Fin r) K
  let D := hD.relativeRootReflectionData
  have hidx : hD.relativeRootIndex α = p :=
    (rootDatum (Fin r) K).root.injective (hD.root_relativeRootIndex α)
  have hcoroot : D.coroot α = (rootDatum (Fin r) K).coroot p :=
    congrArg (rootDatum (Fin r) K).coroot hidx
  let x := (F).torusRestrictReal J ((1 : ℝ) ⊗ₜ[ℤ] blockCharacter K B j)
  have h := D.coroot_mul_form iD (F).torusForm (F).isWeylInvariantInnerProduct_torusForm α x
  rw [hcoroot, pair_restrict_blockCharacter_coroot] at h
  rw [kpBorelRoot, (F).realRootFunctional_eq J]
  let a := (1 : ℝ) ⊗ₜ[ℤ] α.val
  change (F).torusForm x a = ((F).torusForm a a / 2) * _
  linear_combination -h / 2

/-- In complex Borel coordinates the unnormalized root functional is the coordinate difference
multiplied by half the squared ambient root length. -/
theorem kpBorel_rootFunctional (p : Roots) (ν : Fin r → ℂ) :
    (Rpr).rootFunctional hA hT (kpBorelRoot K r p) (kpBorelParameter K r ν) =
      (kpBorelRootScale K r p : ℂ) * (ν p.1.1 - ν p.1.2) := by
  change (Rpr).rootFunctional hA hT (kpBorelRoot K r p)
    (∑ j, ν j ⊗ₜ[ℤ] blockCharacter K B j) = _
  simp only [map_sum, ParabolicRootPresentation.rootFunctional_tmul, realRootFunctional_kpBorel_basis]
  calc
    _ = ∑ j : Fin r, (kpBorelRootScale K r p : ℂ) *
        (ν j * Pi.single (M := fun _ => ℂ) j 1 p.1.1 -
          ν j * Pi.single (M := fun _ => ℂ) j 1 p.1.2) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.single_apply, Complex.ofReal_mul, Int.cast_sub, Complex.ofReal_sub,
        Complex.ofReal_intCast]
      split_ifs <;> simp <;> ring
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [Pi.single_apply, eq_comm]

/-- Regularity for the standard Borel is tested by the inequalities for the positive coordinate
differences, with their root-length factors. -/
theorem kpBorel_isRegularParameter_iff (R : ℝ) (ν : Fin r → ℂ) :
    (Rpr).IsRegularParameter hA hT R (kpBorelParameter K r ν) ↔
      ∀ (i j : Fin r) (h : i < j),
        R < kpBorelRootScale K r ⟨(i, j), ne_of_lt h⟩ * ((ν i).re - (ν j).re) := by
  have hpair (p : Roots) :
      (Rpr).realRootFunctional hA hT (kpBorelRoot K r p)
        (parameterRealPart K P (kpBorelParameter K r ν)) =
      kpBorelRootScale K r p * ((ν p.1.1).re - (ν p.1.2).re) := by
    rw [← (F).re_rootFunctional J, kpBorel_rootFunctional, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
  constructor
  · intro hreg i j h
    have hb := hreg _ ((kpBorel_mem_unipotentRoots_iff K r _).mpr ⟨i, j, h, rfl⟩)
    change R < (Rpr).realRootFunctional hA hT (kpBorelRoot K r ⟨(i, j), ne_of_lt h⟩)
      (parameterRealPart K P (kpBorelParameter K r ν)) at hb
    simpa only [hpair] using hb
  · intro hreg β hβ
    obtain ⟨i, j, h, rfl⟩ := (kpBorel_mem_unipotentRoots_iff K r β).mp hβ
    change R < (Rpr).realRootFunctional hA hT (kpBorelRoot K r ⟨(i, j), ne_of_lt h⟩)
      (parameterRealPart K P (kpBorelParameter K r ν))
    rw [hpair]
    exact hreg i j h

private theorem gap_gt_of_isKPRegularParameter {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {ν : Fin n → ℂ} (hν : IsKPRegularParameter R ν)
    {i j : Fin n} (hij : i < j) : R < (ν i).re - (ν j).re := by
  have hanti : StrictAnti (fun a : Fin n => (ν a).re + R * (a.val : ℝ)) := by
    cases n with
    | zero =>
      intro a
      exact Fin.elim0 a
    | succ n =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro a
      have h := hν a.castSucc a.succ rfl
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith
  have hval : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hmul := mul_le_mul_of_nonneg_left hval hR
  simp only [mul_add, mul_one] at hmul
  have h := hanti hij
  linarith

/-- Every general Borel regularity region contains a diagonal regularity region. -/
theorem kpBorel_exists_kpRegularThreshold (R : ℝ) :
    ∃ R' : ℝ, ∀ ν : Fin r → ℂ, IsKPRegularParameter R' ν →
      (Rpr).IsRegularParameter hA hT R (kpBorelParameter K r ν) := by
  classical
  let bound (p : Roots) := max 0 R / kpBorelRootScale K r p
  have hn (p : Roots) : 0 ≤ bound p :=
    div_nonneg (le_max_left 0 R) (kpBorelRootScale_pos K r p).le
  refine ⟨∑ p, bound p, fun ν hν => (kpBorel_isRegularParameter_iff K r R ν).mpr ?_⟩
  intro i j hij
  let p : Roots := ⟨(i, j), ne_of_lt hij⟩
  have hle : bound p ≤ ∑ q, bound q :=
    Finset.single_le_sum (f := bound) (fun q _ => hn q) (Finset.mem_univ p)
  have hgap := gap_gt_of_isKPRegularParameter (Finset.sum_nonneg fun q _ => hn q) hν hij
  have h := (div_lt_iff₀ (kpBorelRootScale_pos K r p)).mp (hle.trans_lt hgap)
  rw [mul_comm] at h
  exact (le_max_right 0 R).trans_lt h

/-- Every diagonal regularity region contains a general Borel regularity region. -/
theorem kpBorel_exists_regularThreshold (R : ℝ) :
    ∃ R' : ℝ, ∀ ν : Fin r → ℂ,
      (Rpr).IsRegularParameter hA hT R' (kpBorelParameter K r ν) →
      IsKPRegularParameter R ν := by
  classical
  let bound (p : Roots) := kpBorelRootScale K r p * max 0 R
  have hn (p : Roots) : 0 ≤ bound p :=
    mul_nonneg (kpBorelRootScale_pos K r p).le (le_max_left 0 R)
  refine ⟨∑ p, bound p, ?_⟩
  intro ν hν i j hsucc
  have hij : i < j := Fin.lt_def.mpr (by omega)
  let p : Roots := ⟨(i, j), ne_of_lt hij⟩
  have hle : bound p ≤ ∑ q, bound q :=
    Finset.single_le_sum (f := bound) (fun q _ => hn q) (Finset.mem_univ p)
  have hgap := (kpBorel_isRegularParameter_iff K r _ ν).mp hν i j hij
  have h := (mul_lt_mul_iff_right₀ (kpBorelRootScale_pos K r p)).mp (hle.trans_lt hgap)
  exact (le_max_right 0 R).trans_lt h

end Langlands.KazhdanPatterson
