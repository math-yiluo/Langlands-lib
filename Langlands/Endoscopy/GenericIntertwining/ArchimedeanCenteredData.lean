import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTorusParameter
import Langlands.Representation.Archimedean.ComplexJacquetBorel

/-! # Separating the coarse split exponent of a complex principal series -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.Weil.Archimedean ClassicalTits ClassicalWeight
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open Langlands.Archimedean (characterOfParams)
open ComplexClassical SmoothModel SmoothModel.WeylLift
open scoped _root_.Matrix Classical

variable {n : ℕ} {κ : Kind} {C L : Levi κ n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
  {P Q U S : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {g : SplitMatrices L S}

namespace SplitMatrices.Spans

theorem torusExponent_re (hs : g.Spans) {d : Fin n → ComplexCharacterData}
    (hu : IsUnitary (dataCharacter d)) (X : S.splitPart) : (torusExponent S d X).re = 0 := by
  let f := Complex.reLm.comp (show S.splitPart →ₗ[ℝ] ℂ from torusExponent S d)
  have hz : Submodule.span ℝ (Set.range fun y : L.splitCenter => g.eval y.val) ≤
      LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    change (torusExponent S d (g.eval y.val)).re = 0
    rw [torusExponent_apply, g.coe_eval y.property, Complex.re_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [splitMatrix, exponent_left, Complex.mul_re, exponent_re_eq_zero (hu i)]
  rw [show _ = ⊤ from hs] at hz
  exact hz (Submodule.mem_top (x := X))

/-- On a full split centre the integral axes determine a parameter. -/
theorem ext_axes (hs : g.Spans) (h : L.splitCenter = ⊤) {ν μ : S.ComplexDual}
    (he : ∀ i, ν (g.eval (axis i)) = μ (g.eval (axis i))) : ν = μ := by
  let f := (show S.splitPart →ₗ[ℝ] ℂ from ν) - (show S.splitPart →ₗ[ℝ] ℂ from μ)
  have hz : Submodule.span ℝ (Set.range fun y : L.splitCenter => g.eval y.val) ≤
      LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    change ν (g.eval y.val) - μ (g.eval y.val) = 0
    apply sub_eq_zero.mpr
    rw [← hs.shift_eval 1 ν y, ← hs.shift_eval 1 μ y]
    have he' (i : Fin n) : hs.shift 1 ν (restrict L (axis i)) =
        hs.shift 1 μ (restrict L (axis i)) := by
      let x : L.splitCenter := ⟨axis i, by rw [h]; trivial⟩
      have hν := hs.shift_eval 1 ν x
      have hμ := hs.shift_eval 1 μ x
      simpa using hν.trans ((he i).trans hμ.symm)
    have hsum : y.val = ∑ i, y.val i • axis i := by
      ext i
      simp [Finset.sum_apply, axis, Pi.single_apply]
    conv => lhs; rw [hsum]
    conv => rhs; rw [hsum]
    simp only [map_sum, map_zsmul, he']
  rw [show _ = ⊤ from hs] at hz
  apply DFunLike.ext
  intro X
  exact sub_eq_zero.mp (show f X = 0 from hz (Submodule.mem_top (x := X)))

end SplitMatrices.Spans

namespace PinnedPath

variable {E : Type*} [RCLike E] {C' C'' : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}
  (Z : PinnedPath C C' C'' p q F a b w) (d : Fin n → ComplexCharacterData)

/-- Remove the common outer shift on each restricted weight, keeping circle weights. -/
def centeredData (i : Fin n) : ComplexCharacterData :=
  characterOfParams (d i).weight ((d i).exponent -
    Z.shift complexDegree (torusExponent P d) (restrict C (ClassicalTits.axis i)))

theorem centeredData_weight (i : Fin n) : (Z.centeredData d i).weight = (d i).weight := rfl

theorem centeredData_exponent (i : Fin n) : (Z.centeredData d i).exponent =
    (d i).exponent - Z.shift complexDegree (torusExponent P d) (restrict C (ClassicalTits.axis i)) := rfl

theorem centeredData_recover (i : Fin n) (z : ComplexWeil) :
    ((d i).character z : ℂ) = ((Z.centeredData d i).character z : ℂ) *
      (((complexNorm z : ℝˣ) : ℝ) : ℂ) ^
        Z.shift complexDegree (torusExponent P d) (restrict C (ClassicalTits.axis i)) := by
  rw [character_eq_complexNorm, character_eq_complexNorm, centeredData_weight,
    centeredData_exponent, mul_assoc, ← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr (complexNorm z).ne_zero), sub_add_cancel]

theorem centeredData_unit (i : Fin n) (z : ComplexWeil) (hz : ‖(z : ℂ)‖ = 1) :
    (Z.centeredData d i).character z = (d i).character z := by
  apply Units.ext
  rw [ComplexCharacterData.character_eq, ComplexCharacterData.character_eq, centeredData_weight,
    hz, Complex.ofReal_one, Complex.one_cpow, Complex.one_cpow]

variable (f : SplitMatrices L (P.refinement A)) (h : L.splitCenter = ⊤)

include h in
theorem centeredData_axis (i : Fin n) :
    2 * (Z.centeredData d i).exponent =
      P.parabolicRefinementParameter A (torusExponent A d) 0 (f.eval (ClassicalTits.axis i)) := by
  obtain ⟨⟨X,Y⟩, he⟩ := (P.refinementSplitEquiv A).surjective (f.eval (ClassicalTits.axis i))
  have hm : splitMatrix κ ℂ (ClassicalTits.axis i) = X.val + Y.val := by
    rw [← f.coe_eval (show ClassicalTits.axis i ∈ L.splitCenter by rw [h]; trivial), ← he,
      P.coe_refinementSplitEquiv]
  have ho := SplitMatrices.Spans.shift_outer complexDegree hm (Z.root.spans Z.shape)
    (torusExponent P d)
  change ((2 : ℝ) : ℂ) * Z.shift complexDegree (torusExponent P d) (restrict C (ClassicalTits.axis i)) = _ at ho
  rw [Complex.ofReal_ofNat] at ho
  have hv := torusExponent_eval f h d i
  rw [torusExponent_refinement, ← he, P.parabolicRefinementParameter_apply] at hv
  rw [centeredData_exponent, mul_sub, ho, ← hv, ← he, P.parabolicRefinementParameter_apply]
  rw [show (0 : P.ComplexDual) Y = 0 from rfl, add_zero, add_sub_cancel_right]

include f h in
theorem centeredData_forms (hs : f.Spans) :
    torusExponent A (Z.centeredData d) = torusExponent A d ∧
      torusExponent P (Z.centeredData d) = 0 := by
  have he : torusExponent (P.refinement A) (Z.centeredData d) =
      P.parabolicRefinementParameter A (torusExponent A d) 0 :=
    hs.ext_axes h fun i => (torusExponent_eval f h _ i).trans (Z.centeredData_axis d f h i)
  rw [torusExponent_refinement] at he
  have ha (X : A.splitPart) (Y : P.splitPart) :=
    congrArg (fun ν : (P.refinement A).ComplexDual => ν (P.refinementSplitEquiv A (X,Y))) he
  simp only [ParabolicPair.parabolicRefinementParameter_apply] at ha
  constructor
  · apply DFunLike.ext
    intro X
    simpa using ha X 0
  · apply DFunLike.ext
    intro Y
    simpa using ha 0 Y

include f h in
theorem centeredData_unitary (hs : f.Spans) (hu : IsUnitary (dataCharacter d)) :
    IsUnitary (dataCharacter (Z.centeredData d)) := by
  intro i z
  apply norm_character_of_exponent_re_zero (d := Z.centeredData d i) _ z
  obtain ⟨⟨X,Y⟩, he⟩ := (P.refinementSplitEquiv A).surjective (f.eval (ClassicalTits.axis i))
  have ha := Z.centeredData_axis d f h i
  rw [← he, P.parabolicRefinementParameter_apply, show (0 : P.ComplexDual) Y = 0 from rfl] at ha
  have hb := hs.torusExponent_re hu (P.refinementSplitEquiv A (X,0))
  rw [torusExponent_refinement, P.parabolicRefinementParameter_apply] at hb
  have hh := congrArg Complex.re ha
  simp [Complex.mul_re] at hh hb
  linarith

omit [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)] in
private theorem parameter_ext {φ ψ : ClassicalAdjoint.Parameter L .split
    (1 : ComplexWeil →ₜ* ℂˣ)} (he : ∀ z, φ.toFun z = ψ.toFun z) : φ = ψ := by
  cases φ
  cases ψ
  simp only [ClassicalAdjoint.Parameter.mk.injEq]
  exact funext he

theorem centeredData_angular (L : Levi κ n) :
    (torusAdjoint L (dataCharacter (Z.centeredData d))).angularComplex =
      (torusAdjoint L (dataCharacter d)).angularComplex := by
  apply parameter_ext
  intro z
  have hz : ‖(complexAngular z : ℂ)‖ = 1 := by
    change ‖(z : ℂ) / (‖(z : ℂ)‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr z.ne_zero)]
  have he (i : Fin n) : dataCharacter (Z.centeredData d) i (complexAngular z) =
      dataCharacter d i (complexAngular z) := Z.centeredData_unit d i _ hz
  have ht : torusValue (dataCharacter (Z.centeredData d)) (complexAngular z) =
      torusValue (dataCharacter d) (complexAngular z) := funext he
  have hb (b : SplitBC.Family) (j : SplitBC.Index b n) :
      standardCharacters b (dataCharacter (Z.centeredData d)) j (complexAngular z) =
        standardCharacters b (dataCharacter d) j (complexAngular z) := by
    rw [standardCharacters_apply, standardCharacters_apply, ht]
  have hh : ∀ (k : Kind) (j : Fin (ClassicalAdjoint.size k n)),
      dualCharacters k (dataCharacter (Z.centeredData d)) j (complexAngular z) =
        dualCharacters k (dataCharacter d) j (complexAngular z) := by
    intro k j
    cases k with
    | linear => exact he j
    | odd | even => exact hb .sp j
    | symplectic => exact hb .oddSO j
  change glParameter (dualCharacters κ (dataCharacter (Z.centeredData d))) (complexAngular z) =
    glParameter (dualCharacters κ (dataCharacter d)) (complexAngular z)
  apply Units.ext
  rw [coe_glParameter, coe_glParameter]
  simp only [hh]

section Wall

open ArchimedeanFactors LiftScalar SmoothModel.WeylLift.CompactLabel ClassicalAdjoint RelativeGrading
open scoped NNReal

variable {V : ParabolicPair R} {B : ParabolicPair Q.zeroLevi} {M N : Levi κ n}
  {q₁ : Signed n} {F₁ : Frame κ n E G} {a₁ : WeylLift (P.refinement A) (Q.refinement B)}
  {b₁ : WeylLift (Q.refinement B) V} {w₁ : WeylLift (P.refinement A) V}
  (J : Paths C C' C'' p q)
  (Z₁ : PinnedPath L M N p q₁ F₁ a₁ b₁ w₁) (H : Paths L M N p q₁)
  (ht : Twist.split.Fits L) (htC : Twist.split.Fits C)
  (hu : IsUnitary (dataCharacter d)) (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "φ" => torusAdjoint L (dataCharacter d)
local notation "ψ" => torusAdjoint C (dataCharacter (centeredData Z d))
local notation "hψ" => torusAdjoint_bounded C
  (centeredData_unitary Z d Z₁.root.matrices h (Z₁.root.spans Z₁.shape) hu)
local notation "𝒲" => complexBlocks H.P Z₁.hL (le_of_eq H.weights.first) ht
  (Parameter.angularComplex φ)
  (Parameter.angularComplex_bounded φ (torusAdjoint_bounded L hu)) u m hm
local notation "Ξ" => RelativeGrading.spectrum (Z₁.grading H complexDegree) 𝒲
local notation "𝒟" => RelativeGrading.spectrum (Z.grading J complexDegree)
  (complexBlocks J.P Z.hL (le_of_eq J.weights.first) htC (ψ) hψ u m hm)

private theorem congr_blocks
    {ρ ρ' : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ)}
    (hρ : ρ.Bounded) (hρ' : ρ'.Bounded) (he : ρ = ρ') :
    complexBlocks H.P Z₁.hL (le_of_eq H.weights.first) ht ρ hρ u m hm =
      complexBlocks H.P Z₁.hL (le_of_eq H.weights.first) ht ρ' hρ' u m hm := by
  subst ρ'
  rfl

set_option maxHeartbeats 1800000 in
/-- The coarse spectrum uses the parameter with the outer exponent removed.
The fine angular parameter and inner exponent still use the original data. -/
theorem complex_matches_centered {δ : Module.Dual ℝ P.splitPart}
    (hc : (labeling P).crossings (baseLabel P) (atLift a Z.ha) = {δ})
    (hd : RootModel.EvenEntries L R) (ha : a₁.rep = a.rep)
    (hi : R.ad a.rep⁻¹ B.regularElement.val = A.regularElement.val) :
    (Ξ).standard.MatchesPositions a (torusExponent A d) ((𝒟).axis δ)
      ((𝒟).standard.blocks δ) := by
  obtain ⟨hx, ho⟩ := Z.centeredData_forms d Z₁.root.matrices h (Z₁.root.spans Z₁.shape)
  have hu' := Z.centeredData_unitary d Z₁.root.matrices h (Z₁.root.spans Z₁.shape) hu
  have hb := congr_blocks Z₁ H ht u m hm
    (Parameter.angularComplex_bounded (φ) (torusAdjoint_bounded L hu))
    (Parameter.angularComplex_bounded _ (torusAdjoint_bounded L hu'))
    (Z.centeredData_angular d L).symm
  rw [hb, ← hx]
  exact Z₁.complex_matches_torus H Z J ht htC _ hu' u m hm h ho hc hd ha hi

end Wall
end PinnedPath
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
