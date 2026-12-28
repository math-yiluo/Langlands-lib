import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFoldProjection
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalSpectrum

/-! # Relative wall grading using only nonzero restricted weights -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive LiftScalar ClassicalTits ClassicalWeight ClassicalFold
open ArchimedeanFactors SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped Classical Pointwise

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {n : ℕ} {κ : Kind} {L M N : Levi κ n} {p q : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  {A T : Path (Lattice n)} {j k : CompactLabel S}

/-- A wall for each signed nonzero weight, with no direction requested for Levi roots. -/
structure RelativeGrading (j k : CompactLabel S) (P : Path (Weight n)) where
  weights : P.Rays (labeling S) (baseLabel S) j k
  degree : Weight n → ℕ+
  scale : Module.Dual ℝ S.splitPart → ℝˣ

namespace RelativeGrading

variable (D : RelativeGrading j k P)

/-- Each folded label contributes a single inverse lambda factor to the
weight of its signed representative. Only weights in the path support are used. -/
def constants (L : Levi κ n) (lam : Lattice n → ℂˣ) : Module.Dual ℝ S.splitPart → ℂˣ :=
  D.weights.group fun β => ∏ z ∈ (labels L ∪ -labels L).filter
    (fun z => restrict L (signedRep L z) = β), (lam z)⁻¹

theorem constants_one (L : Levi κ n) : D.constants L (fun _ => 1) = fun _ => 1 := by
  funext α
  simp [constants, Path.Rays.group]

/-- Assemble the graded constituents of the relative nilradical. -/
def spectrum (b : Weight n → WallBlock) : RootSpectrum S :=
  D.weights.graded (fun β => (D.degree β, b β)) D.scale

theorem axes (b : Weight n → WallBlock) : (D.spectrum b).TraceAxes :=
  RootSpectrum.graded_traceAxes S _ _

theorem scales (b : Weight n → WallBlock) (hs : ∀ β ∈ P.P₁, (b β).SelfDualScale) :
    (D.spectrum b).ReturnScales (baseLabel S) j k :=
  D.weights.graded_scales (fun β => (D.degree β, b β)) D.scale hs

variable (hP : ClassicalWeight.Realizes L M N p q P x c)
  (hT : ClassicalFold.Realizes L M N p q A T)
  (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
  (hp : L.Relative M p) (hq : M.Relative N q)

local notation "π₀" => hT.projection hP hL hM hN hp hq

theorem constants_eq (lam : Lattice n → ℂˣ) :
    D.constants L lam = D.weights.group ((π₀).group fun z => (lam z)⁻¹) := by
  unfold constants
  apply congrArg D.weights.group
  funext β
  unfold Path.Projection.group Path.Projection.fibre Path.support
  rw [hT.rel₁]
  rfl

include hP hT hL hM hN hp hq

/-- The regrouping gives the prescribed lambda product individually on each lift. -/
theorem constants_products (lam : Lattice n → ℂˣ) :
    (∏ α ∈ (labeling S).crossings (baseLabel S) j, D.constants L lam α) =
      (∏ z ∈ T.first, (lam z)⁻¹) ∧
    (∏ α ∈ (labeling S).crossings j k, D.constants L lam α) =
      (∏ z ∈ T.second, (lam z)⁻¹) ∧
    (∏ α ∈ (labeling S).crossings (baseLabel S) k, D.constants L lam α) =
      ∏ z ∈ T.direct, (lam z)⁻¹ := by
  rw [D.constants_eq hP hT hL hM hN hp hq, D.weights.prod_first, D.weights.prod_second,
    D.weights.prod_direct]
  exact ⟨(π₀).prod_first _, (π₀).prod_second _, (π₀).prod_direct _⟩

/-- The scalar for a return to the initial side of a wall can now be read
from the ordinary folded and weight paths without assigning walls to Levi labels. -/
theorem returnValue {W : Type} [Group W] [TopologicalSpace W] {w : W} {η : W →ₜ* ℂˣ}
    (J : Parameter w η L P) (b : Weight n → WallBlock) (lam : Lattice n → ℂˣ)
    (hd : ∀ β ∈ P.returning, (b β).detMinusOne = (J.V β).val.determinantCharacter w) :
    (D.spectrum b).returnScalar (D.constants L lam) (baseLabel S) j k = J.returnValue T lam := by
  rw [D.constants_eq hP hT hL hM hN hp hq]
  refine (D.weights.graded_returnScalar (fun β => (D.degree β, b β)) D.scale D.weights _
    (fun β => (J.V β).val.determinantCharacter w) hd).trans ?_
  rw [(π₀).prod_pairs]
  rfl

end RelativeGrading
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
