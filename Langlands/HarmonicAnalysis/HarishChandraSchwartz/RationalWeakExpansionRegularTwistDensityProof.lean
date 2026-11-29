import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularIdentity
import Langlands.Representation.LanglandsClassification.StandardParabolicRootPresentation
import Langlands.Representation.Plancherel.DenseOpenUnitaryParameters
import Langlands.Representation.Plancherel.ParabolicRegularUnitaryTwist

/-! # Density of the regular unitary twists of a standard Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open RationalPointFamily UnramifiedOperatorFamily

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup

variable (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (I : Finset (SimpleRoot i ν))

local notation "J" => rootSet i ν I
local notation "M" => Standard.leviScheme i ν J
local notation "L" => standardLeviPoints i ν J
local notation "νL" => leviRationalNormCharacters i ν I

private local instance : TopologicalSpace (rationalPoints M) := rationalPointTopology F (M).X

set_option maxHeartbeats 2000000 in
/-- The central-character tests for the finite normalizer quotient give a
dense subset of the unitary twists that are regular. -/
theorem regularUnitaryTwistDense : RegularUnitaryTwistDenseStatement.{u, uV} i ν I := by
  classical
  intro hG hi hν σ hσ c hc
  let νM : rationalCharacters M → (rationalPoints M →* ℝ≥0ˣ) :=
    fun a => (rationalNormCharacters M a).toMul
  obtain ⟨hM, A, a, g, ha, hg⟩ :=
    standardLeviSplitComponentStatement F G hG T i hi ν hν J (rootSet_subset i ν I)
  let D := RepresentedParabolic.ParabolicDatum.standard i ν hG hi hν J (rootSet_subset i ν I)
  let pres := RepresentedParabolic.ParabolicDatum.standardRootPresentation i ν hG hi hν
    J (rootSet_subset i ν I) a ha g hg
  obtain ⟨⟨ζ, hζ⟩, hcompare⟩ := standardCocharacter F G hG T i hi ν hν J (rootSet_subset i ν I)
  let θ := CommGroupScheme.groupHom ζ ≫ i
  have hP : (Dynamic.parabolic θ).IsRepresentedBy D.p := by
    rw [show Dynamic.parabolic θ = standardParabolic i ν J from (hcompare ζ hζ).1.symm]
    exact Standard.isRepresentedBy_parabolicHom i ν J
  let j : rationalPoints M →* rationalPoints G := rationalPoints.map (D.l ≫ D.p)
  let e := leviRationalPointHomeomorph i ν I
  have hj (x : rationalPoints M) : (e x : rationalPoints G) = j x := by
    rw [leviRationalPointHomeomorph_apply_coe]
    exact congrArg (fun f => rationalPoints.map f x) (Standard.leviToParabolic_comp i ν J).symm
  have hL : RepresentedParabolic.pointImage (D.l ≫ D.p) = L := by
    rw [RepresentedParabolic.pointImage_eq_range_carrier,
      RepresentedParabolic.ParabolicDatum.range_standard_l_comp_p]
  obtain ⟨n, reps, hrep, hfactor⟩ :=
    D.hl.exists_finite_normalizer_representatives_of_dynamicParabolic hG D.hp θ hP
  choose φ hφ using hrep
  let S := Finset.univ.filter (fun t => reps t ∉ RepresentedParabolic.pointImage (D.l ≫ D.p))
  have hmove (t : Fin n) : ∃ x : rationalPoints M, x ∈ Subgroup.center (rationalPoints M) ∧
      (t ∈ S → ∃ a : rationalCharacters M,
        νM a (rationalPoints.map (φ t).hom x) ≠ νM a x) := by
    by_cases ht : t ∈ S
    · have ht' := (Finset.mem_filter.mp ht).2
      by_contra h
      push Not at h
      exact ht' (D.hl.mem_pointImage_of_normalizes_of_norm_of_dynamicParabolic hG θ hP
        (hφ t) fun y hy b => (h y hy).2 b)
    · exact ⟨1, Subgroup.one_mem _, fun h => (ht h).elim⟩
  choose x hx htest using hmove
  let y (t : Fin n) : rationalPoints M := rationalPoints.map (φ t).hom (x t)
  let ex (t : Fin n) : Subgroup.center L := Subgroup.centerCongr e.toMulEquiv ⟨x t, hx t⟩
  let ey (t : Fin n) : Subgroup.center L := Subgroup.centerCongr e.toMulEquiv
    ⟨y t, rationalPoints_map_iso_mem_center (φ t) (hx t)⟩
  let b (t : Fin n) := y t * (x t)⁻¹
  let κ (t : Fin n) := c (ex t) * (c (ey t))⁻¹
  let f (t : Fin n) : unramifiedRegularFunctions νM :=
    unramifiedEvaluationRegular νM (b t) - algebraMap ℂ _ (κ t : ℂ)
  have hf (t : Fin n) (ht : t ∈ S) : f t ≠ 0 := by
    obtain ⟨a, h⟩ := htest t ht
    apply unramifiedEvaluationRegular_sub_algebraMap_ne_zero (b t) a
    intro hz
    apply h
    simp only [b, map_mul, map_inv] at hz
    exact mul_inv_eq_one.mp hz
  have hd := isDenseOpenUnitaryRegion_biInter M S (fun t => {z | (f t).val z ≠ 0})
    (fun t ht => isDenseOpenUnitaryRegion_nonzero M hM (f t) (hf t ht))
  let eU := standardLeviUnitaryCharacterHomeomorph (i := i) (ν := ν) I
  apply (hd.unitary_dense.preimage eU.symm.isOpenMap).mono
  intro χ hχ
  let χM := eU.symm χ
  have hχM (t : Fin n) (ht : t ∈ S) : (f t).val (unitaryToUnramified M χM) ≠ 0 :=
    Set.mem_iInter₂.mp hχ t ht
  let χ₀ : unramifiedCharacters νL := ⟨χ.val, χ.property.1⟩
  let hop := unramifiedCharacter_isOpen_ker νL χ₀
  change IsNormalizerRegular (σ.twist χ₀.val.toMonoidHom hop)
  let χhom := χ₀.val.toMonoidHom
  have : Nontrivial (σ.twist χhom hop) := inferInstanceAs (Nontrivial σ)
  apply isNormalizerRegular_of_centralCharacter _ _
    (twist_hasCentralCharacter σ c hc χhom hop)
  intro w hw heq
  have hwn : (w : rationalPoints G) ∈
      Subgroup.normalizer (parabolicLeviPointSubgroup D.p D.l : Set (rationalPoints G)) := by
    have hLevi := (RepresentedParabolic.pointImage_eq_range_carrier (D.l ≫ D.p)).symm.trans hL
    exact (congrArg (fun U : Subgroup (rationalPoints G) =>
      w.val ∈ Subgroup.normalizer (U : Set (rationalPoints G))) hLevi).mpr w.property
  obtain ⟨φw, hφw⟩ := exists_leviIso_of_mem_normalizer pres w.val hwn
  obtain ⟨t, m, hm⟩ := hfactor w.val φw hφw
  have ht : t ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ht => hw ?_⟩
    have h : w.val ∈ RepresentedParabolic.pointImage (D.l ≫ D.p) := by
      rw [hm]
      exact Subgroup.mul_mem _ ht ⟨m, rfl⟩
    exact (congrArg (fun U : Subgroup (rationalPoints G) => w.val ∈ U) hL).mp h
  have hjφ : j (y t) = reps t * j (x t) * (reps t)⁻¹ := by
    let xt : rationalPoints D.M := x t
    have h := congrArg (fun q => rationalPoints.map q xt) (hφ t)
    exact (RepresentedParabolic.pointMap_comp_apply (φ t).hom (D.l ≫ D.p) xt).symm.trans
      (h.trans (rationalPoints_map_comp_innerIso (p := D.p) (l := D.l) (reps t) xt))
  have hcomm : j (x t) * j m = j m * j (x t) := by
    let mM : rationalPoints M := m
    calc
      j (x t) * j m = j (x t * mM) := (map_mul j _ _).symm
      _ = j (mM * x t) := congrArg j (Subgroup.mem_center_iff.mp (hx t) mM).symm
      _ = j m * j (x t) := map_mul j _ _
  have hcc : Subgroup.centerCongr (normalizerConjugation w).toMulEquiv (ey t) = ex t := by
    apply Subtype.ext
    apply Subtype.ext
    change (w : rationalPoints G)⁻¹ * (e (y t) : rationalPoints G) * w =
      (e (x t) : rationalPoints G)
    have hmj : w.val = reps t * j m := hm
    rw [hj, hj, hjφ, hmj]
    calc
      (reps t * j m)⁻¹ * (reps t * j (x t) * (reps t)⁻¹) * (reps t * j m) =
          (j m)⁻¹ * (j (x t) * j m) := by group
      _ = j (x t) := by rw [hcomm]; group
  have hval := DFunLike.congr_fun heq (ey t)
  change ((χhom.comp (Subgroup.center L).subtype) * c)
      (Subgroup.centerCongr (normalizerConjugation w).toMulEquiv (ey t)) =
    ((χhom.comp (Subgroup.center L).subtype) * c) (ey t) at hval
  rw [hcc] at hval
  change χM.val (x t) * c (ex t) = χM.val (y t) * c (ey t) at hval
  have hb : χM.val (b t) = κ t := by
    simp only [b, map_mul, map_inv, κ]
    rw [mul_inv_eq_iff_eq_mul, mul_comm, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    exact hval.symm
  apply hχM t ht
  change (χM.val (b t) : ℂ) - (κ t : ℂ) = 0
  rw [hb, sub_self]

end Langlands.HarishChandraSchwartz.WeakExpansion
