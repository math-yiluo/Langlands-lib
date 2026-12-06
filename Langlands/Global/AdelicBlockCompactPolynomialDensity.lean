import Langlands.Global.AdelicBlockCompactAverageSections
import Langlands.Global.HeckeDeterminantLocalConstancy
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Density of polynomial angular tests on the standard compact -/

noncomputable section

open NumberField IsDedekindDomain Set Filter
open scoped Classical ContDiff Matrix.Norms.Operator Pointwise RestrictedProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Global.AdelicBlockScalarSections

open Langlands.Archimedean PrimitiveAdelicHeight

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

local notation "K" => standardCompact F n
local notation "KF" => FiniteAdelicGL.standardIntegral F n
local notation "A" => ArchimedeanMatrix F n
local notation "coords" => standardCompactProductEquiv F n

/-- Polynomial angular tests whose finite factor is invariant under a finite level. -/
def compactPolynomialTests : Submonoid C(K, ℂ) where
  carrier := {a | ∃ (p : A → ℂ) (b : C(KF, ℂ)), p ∈ realCoordinatePolynomials A ∧
    (∃ (J : OpenSubgroup (FiniteAdelicGL F n)) (hJ : J.toSubgroup ≤ (KF).toSubgroup),
      ∀ l (j : J), b (l * Subgroup.inclusion hJ j) = b l) ∧
    ∀ k, a k = compactPolynomialTest F p b k}
  one_mem' := ⟨1, 1, (realCoordinatePolynomials A).one_mem,
    ⟨KF, le_rfl, fun _ _ => rfl⟩, fun k => by simp [compactPolynomialTest]⟩
  mul_mem' := by
    rintro a a' ⟨p, b, hp, ⟨J, hJ, hb⟩, ha⟩ ⟨p', b', hp', ⟨J', hJ', hb'⟩, ha'⟩
    refine ⟨p * p', b * b', (realCoordinatePolynomials A).mul_mem hp hp', ?_, fun k => ?_⟩
    · refine ⟨J ⊓ J', fun _ hj => hJ hj.1, fun l j => ?_⟩
      change b (l * ⟨j.val, hJ j.property.1⟩) * b' (l * ⟨j.val, hJ' j.property.2⟩) = b l * b' l
      exact congrArg₂ (· * ·) (hb l ⟨j.val, j.property.1⟩) (hb' l ⟨j.val, j.property.2⟩)
    · simp only [ContinuousMap.mul_apply, ha, ha', compactPolynomialTest, Pi.mul_apply]
      exact mul_mul_mul_comm _ _ _ _

private theorem star_mem_compactPolynomialTests {a : C(K, ℂ)}
    (ha : a ∈ compactPolynomialTests F n) : star a ∈ compactPolynomialTests F n := by
  obtain ⟨p, b, hp, ⟨J, hJ, hb⟩, he⟩ := ha
  refine ⟨star p, star b, star_mem_realCoordinatePolynomials hp, ⟨J, hJ, fun l j => ?_⟩, ?_⟩
  · simp only [ContinuousMap.star_apply, hb l j]
  · intro k
    simp only [ContinuousMap.star_apply, he, compactPolynomialTest, star_mul', Pi.star_apply]

private theorem exists_finiteLevel_test_ne (x y : KF) (hxy : x ≠ y) :
    ∃ (b : C(KF, ℂ)) (J : OpenSubgroup (FiniteAdelicGL F n))
      (hJ : J.toSubgroup ≤ (KF).toSubgroup),
      (∀ l (j : J), b (l * Subgroup.inclusion hJ j) = b l) ∧ b x ≠ b y := by
  let Gf := FiniteAdelicGL F n
  let z : Gf := x.val⁻¹ * y.val
  have hz : z ≠ 1 := by
    intro h
    apply hxy
    exact Subtype.ext (inv_mul_eq_one.mp h)
  let : T2Space (FiniteAdeleRing (𝓞 F) F) :=
    inferInstanceAs (T2Space (Πʳ v : FinitePlace F,
      [FiniteCompletion F v, v.adicCompletionIntegers F]))
  let : T2Space (Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    inferInstanceAs (T2Space (Fin n → Fin n → FiniteAdeleRing (𝓞 F) F))
  let : T1Space Gf := inferInstanceAs (T1Space (FiniteAdelicGL F n))
  let U : Set Gf := (KF : Set Gf) ∩ {z}ᶜ
  have hU : IsOpen U := (KF).isOpen.inter isClosed_singleton.isOpen_compl
  let : NonarchimedeanGroup Gf := finiteAdelicGL_nonarchimedeanGroup F n
  obtain ⟨J, hJU⟩ := NonarchimedeanGroup.is_nonarchimedean U (hU.mem_nhds ⟨(KF).one_mem, Ne.symm hz⟩)
  have hJ : J.toSubgroup ≤ (KF).toSubgroup := fun _ h => (hJU h).1
  let C : Set KF := (fun l : KF => x.val⁻¹ * l.val) ⁻¹' (J : Set Gf)
  have hC : IsClopen C := J.isClopen.preimage (continuous_const.mul continuous_subtype_val)
  have hfrontier : ∀ l ∈ frontier C, (1 : ℂ) = 0 := by
    rw [hC.frontier_eq]
    exact fun _ hl => (notMem_empty _ hl).elim
  let b : C(KF, ℂ) :=
    ⟨fun l => if l ∈ C then 1 else 0, continuous_const.if hfrontier continuous_const⟩
  refine ⟨b, J, hJ, fun l j => ?_, ?_⟩
  · have hcoset : l * Subgroup.inclusion hJ j ∈ C ↔ l ∈ C := by
      change x.val⁻¹ * (l.val * j.val) ∈ J ↔ x.val⁻¹ * l.val ∈ J
      rw [← mul_assoc]
      exact J.toSubgroup.mul_mem_cancel_right j.property
    change (if l * Subgroup.inclusion hJ j ∈ C then (1 : ℂ) else 0) =
      (if l ∈ C then 1 else 0)
    rw [hcoset]
  · have hx : x ∈ C := by
      change x.val⁻¹ * x.val ∈ J
      rw [inv_mul_cancel]
      exact J.one_mem
    have hy : y ∉ C := fun hy => (hJU hy).2 (mem_singleton z)
    change (if x ∈ C then (1 : ℂ) else 0) ≠ (if y ∈ C then 1 else 0)
    simp [hx, hy]

private theorem compactPolynomialTests_separate (x y : K) (hxy : x ≠ y) :
    ∃ a : C(K, ℂ), a ∈ compactPolynomialTests F n ∧ a x ≠ a y := by
  by_cases hinf : ((coords) x).1 = ((coords) y).1
  · have hfin : ((coords) x).2 ≠ ((coords) y).2 :=
      fun h => hxy ((coords).injective (Prod.ext hinf h))
    obtain ⟨b, J, hJ, hb, hne⟩ := exists_finiteLevel_test_ne F n _ _ hfin
    let a : C(K, ℂ) := ⟨fun k => b ((coords) k).2,
      b.continuous.comp (continuous_snd.comp (coords).continuous)⟩
    exact ⟨a, ⟨1, b, (realCoordinatePolynomials A).one_mem, ⟨J, hJ, hb⟩,
      fun k => by simp [a, compactPolynomialTest]⟩, hne⟩
  · have hMatrix : Function.Injective (compactMatrix F (n := n)) :=
      Units.val_injective.comp ((archimedeanGLCoordinates F n).injective.comp Subtype.val_injective)
    have hc : Continuous (compactMatrix F (n := n)) :=
      Units.continuous_val.comp ((archimedeanGLCoordinates F n).continuous.comp continuous_subtype_val)
    let t (k : K) : A := compactMatrix F ((coords) k).1
    obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr (hMatrix.ne hinf))
    let p : A → ℂ := fun z => L z
    have hp : p ∈ realCoordinatePolynomials A := realLinear_mem_realCoordinatePolynomials L
    let a : C(K, ℂ) := ⟨p ∘ t, (contDiff_of_mem_realCoordinatePolynomials hp).continuous.comp
      (hc.comp (continuous_fst.comp (coords).continuous))⟩
    refine ⟨a, ⟨p, 1, hp, ⟨KF, le_rfl, fun _ _ => rfl⟩,
      fun k => by simp [a, t, compactPolynomialTest]⟩, ?_⟩
    intro h
    apply hL
    rw [map_sub, sub_eq_zero]
    exact Complex.ofReal_injective h

/-- The linear span of the polynomial angular tests is uniformly dense. -/
def CompactPolynomialTestDensityStatement : Prop :=
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_standardCompact F n)
  Dense (Submodule.span ℂ (compactPolynomialTests F n : Set C(K, ℂ)) : Set C(K, ℂ))

theorem compactPolynomialTestDensity : CompactPolynomialTestDensityStatement F n := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_standardCompact F n)
  let W := compactPolynomialTests F n
  let V := StarAlgebra.adjoin ℂ (W : Set C(K, ℂ))
  have hW : star (W : Set C(K, ℂ)) ⊆ W := by
    intro a ha
    change a ∈ compactPolynomialTests F n
    simpa only [star_star] using star_mem_compactPolynomialTests F n (Set.mem_star.mp ha)
  have hspan : V.toSubalgebra.toSubmodule = Submodule.span ℂ (W : Set C(K, ℂ)) := by
    rw [StarAlgebra.adjoin_eq_span, union_eq_left.mpr hW, Submonoid.closure_eq]
  have hsep : V.SeparatesPoints := by
    intro x y hxy
    obtain ⟨a, ha, hne⟩ := compactPolynomialTests_separate F n x y hxy
    exact ⟨a, ⟨a, StarAlgebra.subset_adjoin ℂ _ ha, rfl⟩, hne⟩
  change Dense (Submodule.span ℂ (W : Set C(K, ℂ)) : Set C(K, ℂ))
  rw [← hspan]
  intro a
  change a ∈ closure (V : Set C(K, ℂ))
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints V hsep]
  exact StarSubalgebra.mem_top

end Langlands.Global.AdelicBlockScalarSections
