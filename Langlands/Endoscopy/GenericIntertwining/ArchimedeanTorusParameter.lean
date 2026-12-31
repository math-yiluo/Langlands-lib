import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCorootProjection
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviDiagonal
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalAdjoint

/-! # Complex principal series and diagonal refinement of Weil parameters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Weil.Archimedean ClassicalTits ClassicalAdjoint
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix Classical

variable {n : ℕ} {κ : Kind} {L C : Levi κ n}

namespace ComplexClassical

/-- The ordered characters of the standard representation of the dual group. -/
def dualCharacters (κ : Kind) (χ : TorusCharacter n) : TorusCharacter (size κ n) :=
  match κ with
  | .linear => χ
  | .symplectic => standardCharacters .oddSO χ
  | .odd | .even => standardCharacters .sp χ

theorem dualCharacters_low (χ : TorusCharacter n) (i : Fin n) :
    dualCharacters κ χ (low (k := κ) i) = χ i := by
  cases κ <;> simp [dualCharacters, standardCharacters, low, i.isLt]
  rfl

theorem dualCharacters_unitary {χ : TorusCharacter n} (hu : IsUnitary χ) :
    IsUnitary (dualCharacters κ χ) := by
  cases κ with
  | linear => exact hu
  | symplectic => exact hu.standardCharacters .oddSO
  | odd | even => exact hu.standardCharacters .sp

theorem dualCharacters_mem (χ : TorusCharacter n) (z : ComplexWeil) :
    glParameter (dualCharacters κ χ) z ∈ group κ n := by
  cases κ with
  | linear => intro h; exact (h rfl).elim
  | symplectic =>
    exact mem_adjoint_group (k := .symplectic) (n := n) _ z
      (fun i => rev_standardCharacters .oddSO χ i z) (det_standardCharacters .oddSO χ z)
  | odd =>
    exact mem_adjoint_group (k := .odd) (n := n) _ z
      (fun i => rev_standardCharacters .sp χ i z) (det_standardCharacters .sp χ z)
  | even =>
    exact mem_adjoint_group (k := .even) (n := n) _ z
      (fun i => rev_standardCharacters .sp χ i z) (det_standardCharacters .sp χ z)

/-- The torus representative of the split parameter in any dual Levi. -/
def torusAdjoint (L : Levi κ n) (χ : TorusCharacter n) :
    Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ) :=
  adjointDiagonal L (dualCharacters κ χ) (dualCharacters_mem χ)

theorem torusAdjoint_symplectic (L : Levi .symplectic n) (χ : TorusCharacter n) :
    torusAdjoint L χ = symplecticAdjoint L χ := rfl

theorem torusAdjoint_odd (L : Levi .odd n) (χ : TorusCharacter n) :
    torusAdjoint L χ = oddAdjoint L χ := rfl

theorem torusAdjoint_even (L : Levi .even (n+1)) (χ : TorusCharacter (n+1)) :
    torusAdjoint L χ = evenAdjoint L χ := rfl

theorem torusAdjoint_bounded (L : Levi κ n) {χ : TorusCharacter n} (hu : IsUnitary χ) :
    (torusAdjoint L χ).Bounded := adjointDiagonal_bounded L _ (dualCharacters_unitary hu)

theorem torusAdjoint_conjugate (C L : Levi κ n) (χ : TorusCharacter n) :
    (torusAdjoint C χ).LeviConjugate (torusAdjoint L χ) := by
  refine ⟨1, (group κ n).one_mem, AntiForm.blocks_one _, fun z => ?_⟩
  rw [inv_one, one_mul, mul_one]
  rfl

theorem torusAdjoint_det (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤)
    (χ : TorusCharacter n) (i : Fin n) (z : ComplexWeil) :
    ((torusAdjoint L χ).blockMatrix i z).det = (χ i z : ℂ) := by
  rw [Parameter.block_det_of_full _ ht h]
  change (glParameter (dualCharacters κ χ) z).val (low i) (low i) = _
  rw [coe_glParameter, Matrix.diagonal_apply_eq, dualCharacters_low]

end ComplexClassical

namespace ArchimedeanClassical

open ClassicalWeight ComplexClassical SmoothModel SmoothModel.WeylLift
open RelativeGrading ArchimedeanFactors LiftScalar SmoothModel.WeylLift.CompactLabel
open scoped NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
  {S V T : ParabolicPair R}

/-- The differential on the positive real axes of the diagonal torus. -/
def torusExponent (S : ParabolicPair R) (d : Fin n → ComplexCharacterData) : S.ComplexDual :=
  exponentDual S (left κ) (fun i => 2 * (d i).exponent)

theorem torusExponent_symplectic (d : Fin n → ComplexCharacterData) :
    torusExponent (κ := .symplectic) (bcBorel .sp n).pair d = bcExponent .sp d := rfl

theorem torusExponent_odd (d : Fin n → ComplexCharacterData) :
    torusExponent (κ := .odd) (bcBorel .oddSO n).pair d = bcExponent .oddSO d := rfl

theorem torusExponent_even (d : Fin (n+1) → ComplexCharacterData) :
    torusExponent (κ := .even) (evenBorel n).pair d = evenExponent n d := rfl

theorem torusExponent_apply (S : ParabolicPair R) (d : Fin n → ComplexCharacterData)
    (X : S.splitPart) :
    torusExponent S d X = ∑ i, 2 * (d i).exponent * X.val (left κ i) (left κ i) := rfl

theorem torusExponent_refinement (P : ParabolicPair R) (A : ParabolicPair P.zeroLevi)
    (d : Fin n → ComplexCharacterData) :
    torusExponent (P.refinement A) d =
      P.parabolicRefinementParameter A (torusExponent A d) (torusExponent P d) := by
  unfold ParabolicPair.ComplexDual
  apply LinearMap.ext
  intro X
  obtain ⟨⟨Y,Z⟩, rfl⟩ := (P.refinementSplitEquiv A).surjective X
  refine Eq.trans (b := torusExponent A d Y + torusExponent P d Z) ?_
    (P.parabolicRefinementParameter_apply A _ _ Y Z).symm
  change torusExponent (P.refinement A) d (P.refinementSplitEquiv A (Y,Z)) = _
  simp only [torusExponent_apply, ParabolicPair.coe_refinementSplitEquiv, Matrix.add_apply,
    mul_add, Finset.sum_add_distrib]

theorem torusExponent_eval (g : SplitMatrices L S) (h : L.splitCenter = ⊤)
    (d : Fin n → ComplexCharacterData) (i : Fin n) :
    torusExponent S d (g.eval (axis i)) = 2 * (d i).exponent := by
  have hi : axis i ∈ L.splitCenter := by rw [h]; trivial
  rw [torusExponent_apply, g.coe_eval hi]
  simp [splitMatrix, exponent_left, axis, Pi.single_apply]

namespace PinnedPath

variable {E : Type*} [RCLike E] {M N : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift S V} {b : WeylLift V T} {w : WeylLift S T}
  (Z : PinnedPath L M N p q F a b w)

theorem complexRadial_torus (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤)
    (d : Fin n → ComplexCharacterData) :
    Z.ComplexRadial (torusAdjoint L (dataCharacter d)) (torusExponent S d) := by
  intro i t
  rw [torusAdjoint_det ht h, torusExponent_eval _ h]
  exact radialUnit_value (d i) t

section Wall

variable {P Q U : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {B : ParabolicPair Q.zeroLevi} {C' C'' : Levi κ n} {q' : Signed n}
  {F₀ : Frame κ n E G} {a₀ : WeylLift P Q} {b₀ : WeylLift Q U} {w₀ : WeylLift P U}
  {a₁ : WeylLift (P.refinement A) (Q.refinement B)} {b₁ : WeylLift (Q.refinement B) V}
  {w₁ : WeylLift (P.refinement A) V}
  (Z₁ : PinnedPath L M N p q F a₁ b₁ w₁) (H : Paths L M N p q)
  (Z₀ : PinnedPath C C' C'' p q' F₀ a₀ b₀ w₀) (J : Paths C C' C'' p q')
  (ht : Twist.split.Fits L) (htC : Twist.split.Fits C)
  (d : Fin n → ComplexCharacterData) (hu : IsUnitary (dataCharacter d))
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "φ" => torusAdjoint L (dataCharacter d)
local notation "ψ" => torusAdjoint C (dataCharacter d)
local notation "𝒲" => complexBlocks H.P Z₁.hL (le_of_eq H.weights.first) ht
  (Parameter.angularComplex φ)
  (Parameter.angularComplex_bounded φ (torusAdjoint_bounded L hu)) u m hm
local notation "Ξ" => RelativeGrading.spectrum (Z₁.grading H complexDegree) 𝒲
local notation "𝒟" => RelativeGrading.spectrum (Z₀.grading J complexDegree)
  (complexBlocks J.P Z₀.hL (le_of_eq J.weights.first) htC (ψ) (torusAdjoint_bounded C hu) u m hm)

set_option maxHeartbeats 1200000 in
/-- With zero outer exponent the entire radial test comes from the inner
principal series, and the diagonal comparison uses the identity matrix. -/
theorem complex_matches_torus (h : L.splitCenter = ⊤) (ho : torusExponent P d = 0)
    {δ : Module.Dual ℝ P.splitPart}
    (hc : (labeling P).crossings (baseLabel P) (atLift a₀ Z₀.ha) = {δ})
    (hd : RootModel.EvenEntries L R) (ha : a₁.rep = a₀.rep)
    (hi : R.ad a₀.rep⁻¹ B.regularElement.val = A.regularElement.val) :
    (Ξ).standard.MatchesPositions a₀ (torusExponent A d) ((𝒟).axis δ)
      ((𝒟).standard.blocks δ) := by
  have hr := Z₁.complexRadial_torus ht h d
  rw [torusExponent_refinement, ho] at hr
  exact Z₁.complex_matches_of_radial H Z₀ J h _ (φ) hr hc ht htC (ψ)
    (torusAdjoint_bounded L hu) (torusAdjoint_bounded C hu) u m hm hd ha hi
    (Parameter.refinesDiagonal_of_conjugate _ _ ht h (torusAdjoint_conjugate C L _))

end Wall
end PinnedPath
end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
