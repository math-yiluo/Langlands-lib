import Langlands.Algebra.NilpotentAdjointEulerElement
import Langlands.Geometry.Manifold.LinearLieGroup.Exponential
import Langlands.Representation.Archimedean.HarishChandraAdjointJordan
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceInfinitesimal
import Batteries.Tactic.OpenPrivate

/-! # Contraction to the semisimple adjoint factor -/

noncomputable section

open Filter LieAlgebra Module Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Geometry.Manifold Langlands.LinearAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

open private boundarylessExponential_smul from Langlands.Geometry.Manifold.BoundarylessExponential
open private exp_endomorphism_apply_eq_self from Langlands.Geometry.Manifold.AdjointOneParameterExponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "Ad(" a ")" => groupTangentConjugation (E := E) (G := G) I a
local notation "D(" a ")" => conjugationDifference (E := E) (G := G) I a

omit [I.Boundaryless] [T2Space G] in
private theorem exists_fixed_lie_eq_of_isNilpotent_ad
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl (LinearMap.range (D(a))) (LinearMap.ker (D(a)))) (X : 𝔤)
    (hX : X ∈ derivedSeries ℝ 𝔤 1) (hN : IsNilpotent (ad ℝ 𝔤 X))
    (hfix : (Ad(a)) X = X) :
    ∃ Z : realAdjointFixedSubalgebra I a, ⁅(Z : 𝔤), X⁆ = X := by
  let S := derivedSeries ℝ 𝔤 1
  let : IsKilling ℝ S := isKilling_derived_of_radical_eq_center hclass.1
  let x : S := ⟨X, hX⟩
  have hx : IsNilpotent (ad ℝ S x) := by
    obtain ⟨n, hn⟩ := hN
    refine ⟨n, LinearMap.ext fun y => Subtype.ext ?_⟩
    have h := LieSubalgebra.coe_ad_pow ℝ 𝔤 (S : LieSubalgebra ℝ 𝔤) x y n
    rw [hn] at h
    exact h
  obtain ⟨e, he⟩ := exists_lie_eq_of_isNilpotent_ad x hx
  let B : End ℝ 𝔤 := D(a⁻¹)
  have hB (y : 𝔤) : B y = (Ad(a)) y - y := by
    change (Ad((a⁻¹)⁻¹)) y - y = _
    rw [inv_inv]
  have hBC : IsCompl B.range B.ker := by
    change IsCompl (LinearMap.range (D(a⁻¹))) (LinearMap.ker (D(a⁻¹)))
    rwa [range_conjugationDifference_inv I a, ker_conjugationDifference_inv I a]
  have he' : (e : 𝔤) ∈ B.range ⊔ B.ker := hBC.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨v, hv, z, hz, hvz⟩ := Submodule.mem_sup.mp he'
  have haz : (Ad(a)) z = z := sub_eq_zero.mp ((hB z).symm.trans hz)
  have hzr : z ∈ realAdjointFixedSubalgebra I a := sub_eq_zero.mpr haz
  have hvR : ⁅(v : 𝔤), X⁆ ∈ B.range := by
    obtain ⟨p, hp⟩ := hv
    refine ⟨⁅(p : 𝔤), X⁆, ?_⟩
    rw [hB, groupTangentConjugation_lie I a, hfix, ← sub_lie, ← hB]
    exact congrArg (fun y : 𝔤 => ⁅y, X⁆) hp
  have hEz : ⁅(v : 𝔤), X⁆ + ⁅(z : 𝔤), X⁆ = X := by
    rw [← add_lie, hvz]
    exact congrArg Subtype.val he
  have hBz : B ⁅(z : 𝔤), X⁆ = 0 := by
    rw [hB, groupTangentConjugation_lie I a, haz, hfix, sub_self]
  have hBX : B X = 0 := (hB X).trans (sub_eq_zero.mpr hfix)
  have hvK : ⁅(v : 𝔤), X⁆ ∈ B.ker := by
    have h := congrArg B hEz
    rwa [map_add, hBz, add_zero, hBX] at h
  have hv₀ := (Submodule.disjoint_def.mp hBC.disjoint) _ hvR hvK
  exact ⟨⟨z, hzr⟩, by simpa only [hv₀, zero_add] using hEz⟩

private theorem adjoint_exponential_smul_of_lie_eq (Z X : 𝔤) (h : ⁅Z, X⁆ = X) (t : ℝ) :
    (Ad(boundarylessExponential I (t • (Z : E)))) X = Real.exp t • X := by
  let A : E →L[ℝ] E := t • continuousLieAdjoint (G := G) I Z
  let B : E →L[ℝ] E := t • 1
  let C := A - B
  have hC : C X = 0 := by
    change t • (continuousLieAdjoint (G := G) I Z) X - t • (show E from X) = 0
    have hZ : (continuousLieAdjoint (G := G) I Z) X = (show E from X) :=
      (continuousLieAdjoint_apply I Z X).trans h
    rw [hZ, sub_self]
  have hAd : (Ad(boundarylessExponential (G := G) I (t • (show E from Z)))) = NormedSpace.exp A :=
    (congrArg (groupTangentConjugation I) (boundarylessExponential_smul (G := G) I t Z)).trans
      (groupTangentConjugation_boundarylessOneParameterSubgroup I Z t)
  rw [hAd]
  change NormedSpace.exp A X = _
  have heq : A = B + C := by unfold C; abel
  rw [heq, Langlands.LinearLieGroup.exp_add_of_commute' ((Commute.one_left C).smul_left t)]
  change NormedSpace.exp B (NormedSpace.exp C X) = _
  rw [exp_endomorphism_apply_eq_self hC]
  change NormedSpace.exp (algebraMap ℝ (E →L[ℝ] E) t) X = _
  rw [← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ]
  rfl

omit [I.Boundaryless] [T2Space G] in
/-- The closure of a conjugacy class meets the set of elements at which
the kernel and range of the conjugation difference are complementary. -/
def HasSplitAdjointConjugacyLimit (g : G) : Prop :=
  ∃ a : G, IsCompl (LinearMap.range (D(a))) (LinearMap.ker (D(a))) ∧
    a ∈ closure (Set.range fun k : G => k * g * k⁻¹)

set_option maxHeartbeats 4600000 in
/-- Every Harish-Chandra class group element has a split adjoint
element in the closure of its conjugacy class. -/
theorem hasSplitAdjointConjugacyLimit (hclass : IsHarishChandraClass (G := G) I) (g : G) :
    HasSplitAdjointConjugacyLimit I g := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨a, X, hX, hA, hN, hfix, hg⟩ := hasHarishChandraAdjointJordanDecomposition I hclass g
  have hAs : Module.End.IsSemisimple (Ad(a)).toLinearMap :=
    hA.symm ▸ (jordanSemisimplePart_properties ((Ad(g)).toLinearMap)).2.2.1
  have ha := isCompl_conjugationDifference_of_adjoint_semisimple I a hAs
  obtain ⟨Z, hZ⟩ := exists_fixed_lie_eq_of_isNilpotent_ad I hclass a ha X hX hN hfix
  let X₀ : E := X
  let Z₀ : E := (Z : 𝔤)
  let k (t : ℝ) : G := boundarylessExponential I (t • Z₀)
  have hconj (t : ℝ) : k t * g * (k t)⁻¹ = a * boundarylessExponential I (Real.exp t • X₀) := by
    have hka : Commute (k t) a := commute_boundarylessExponential_fixed I a Z t
    rw [hg, ← mul_assoc (k t) a, hka.eq, mul_assoc a, mul_assoc a]
    apply congrArg (a * ·)
    have hc := conjugation_boundarylessExponential (E := E) I (k t) X₀
    have hscaled : (Ad(k t)) X₀ = Real.exp t • X₀ :=
      adjoint_exponential_smul_of_lie_eq (E := E) (G := G) I (Z : 𝔤) X hZ t
    exact hc.trans (congrArg (boundarylessExponential (G := G) I) hscaled)
  have hY : Tendsto (fun t : ℝ => Real.exp t • X₀) atBot (𝓝 (0 : E)) := by
    simpa only [zero_smul] using Real.tendsto_exp_atBot.smul_const X₀
  have hcont : Continuous (fun Y : E => a * boundarylessExponential I Y) :=
    continuous_const.mul (contMDiff_boundarylessExponential I).continuous
  have hlim : Tendsto (fun t : ℝ => k t * g * (k t)⁻¹) atBot (𝓝 a) := by
    rw [funext hconj]
    have h := hcont.continuousAt.tendsto.comp hY
    change Tendsto (fun t : ℝ => a * boundarylessExponential I (Real.exp t • X₀)) atBot
      (𝓝 (a * boundarylessExponential I 0)) at h
    simpa only [boundarylessExponential_zero, mul_one] using h
  exact ⟨a, ha, mem_closure_of_tendsto hlim (Eventually.of_forall fun t => ⟨k t, rfl⟩)⟩

end Langlands.Archimedean
