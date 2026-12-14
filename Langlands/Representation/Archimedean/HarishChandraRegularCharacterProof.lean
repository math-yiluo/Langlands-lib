import Langlands.Geometry.Manifold.BoundarylessVectorCharts
import Langlands.Representation.Archimedean.HarishChandraVectorCharacter

/-! # Harish-Chandra regularity for irreducible unitary characters -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open MeasureTheory Set
open scoped Manifold ContDiff TensorProduct
open Langlands.Analysis Langlands.Geometry.Manifold

namespace Langlands.Archimedean

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*}

private structure BracketLaws (b : E → E → E) : Prop where
  add_lie : ∀ x y z, b (x + y) z = b x z + b y z
  lie_add : ∀ x y z, b x (y + z) = b x y + b x z
  lie_self : ∀ x, b x x = 0
  leibniz_lie : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z)
  lie_smul : ∀ (t : ℝ) x y, b x (t • y) = t • b x y

private def modelAdjointConditions (b : E → E → E) (h : BracketLaws b) (A : G → E →L[ℝ] E) : Prop :=
  letI : LieRing E := { (inferInstance : AddCommGroup E) with
    bracket := b
    add_lie := h.add_lie
    lie_add := h.lie_add
    lie_self := h.lie_self
    leibniz_lie := h.leibniz_lie }
  letI : LieAlgebra ℝ E := { (inferInstance : Module ℝ E) with lie_smul := h.lie_smul }
  LieAlgebra.radical ℝ E = LieAlgebra.center ℝ E ∧
    let basis := (Module.finBasis ℝ E).baseChange ℂ
    ∀ g : G, ∃ Xs : List (ℂ ⊗[ℝ] E),
      LinearMap.toMatrix basis basis ((A g).toLinearMap.baseChange ℂ) =
        (Xs.map fun X => NormedSpace.exp (LinearMap.toMatrix basis basis (LieAlgebra.ad ℂ _ X))).prod

private theorem modelAdjointConditions_congr {b b' : E → E → E} {h : BracketLaws b}
    {h' : BracketLaws b'} {A A' : G → E →L[ℝ] E} (hb : b = b') (ha : A = A') :
    modelAdjointConditions b h A → modelAdjointConditions b' h' A' := by
  subst b' A'
  exact id

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "J" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

omit [I.Boundaryless] in
private theorem modelLieBracket_laws : BracketLaws (modelLieBracket I G) :=
  ⟨fun (x y z : 𝔤) => add_lie x y z, fun (x y z : 𝔤) => lie_add x y z,
    fun (x : 𝔤) => lie_self x, fun (x y z : 𝔤) => leibniz_lie x y z,
    fun (t : ℝ) (x y : 𝔤) => lie_smul t x y⟩

/-- The Harish-Chandra class conditions persist when extended charts are
used as charts into the model vector space. -/
theorem isHarishChandraClass_boundarylessVectorCharts (h : IsHarishChandraClass (G := G) I) :
    letI := boundarylessVectorCharts I G
    letI := lieGroup_boundarylessVectorCharts I G
    IsHarishChandraClass (G := G) J := by
  let := boundarylessVectorCharts I G
  let := lieGroup_boundarylessVectorCharts I G
  have h₁ : modelAdjointConditions (modelLieBracket I G) (modelLieBracket_laws I)
      (fun g : G => groupTangentConjugation I g) := ⟨h.1, h.2.2.1⟩
  have h₂ : modelAdjointConditions (modelLieBracket J G) (modelLieBracket_laws J)
      (fun g : G => groupTangentConjugation J g) :=
    modelAdjointConditions_congr (funext fun x => funext fun y =>
      (bracket_boundarylessVectorCharts I (G := G) x y).symm)
      (funext fun g => (groupTangentConjugation_boundarylessVectorCharts I g).symm) h₁
  exact ⟨h₂.1, h.2.1, h₂.2, h.2.2.2⟩

omit [FiniteDimensional ℝ E] in
private theorem regular_vectorCharts (g : G) :
    letI := boundarylessVectorCharts I G
    letI := lieGroup_boundarylessVectorCharts I G
    IsHarishChandraRegular J g ↔ IsHarishChandraRegular I g := by
  let := boundarylessVectorCharts I G
  let := lieGroup_boundarylessVectorCharts I G
  let d (A : E →L[ℝ] E) := Module.finrank ℝ (Module.End.maxGenEigenspace A.toLinearMap 1)
  have h (x : G) : adjointGeneralizedFixedDimension J x = adjointGeneralizedFixedDimension I x :=
    congrArg d (groupTangentConjugation_boundarylessVectorCharts I x)
  simp only [IsHarishChandraRegular, h]

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}

/-- Smooth tests in the original model are smooth in the vector atlas,
with the same integrated action. -/
theorem IrreducibleUnitaryHilbertRepresentation.isRegularCharacterFunction_of_vectorCharts
    (μ : Measure G) [μ.IsHaarMeasure] (π : IrreducibleUnitaryHilbertRepresentation G K) {Θ : G → ℂ}
    (h : letI := boundarylessVectorCharts I G
         letI := lieGroup_boundarylessVectorCharts I G
         π.IsRegularCharacterFunction J μ Θ) : π.IsRegularCharacterFunction I μ Θ := by
  let := boundarylessVectorCharts I G
  let := lieGroup_boundarylessVectorCharts I G
  have hr : {g : G | IsHarishChandraRegular I g} = {g : G | IsHarishChandraRegular J g} :=
    Set.ext fun g => (regular_vectorCharts I g).symm
  refine ⟨hr.symm ▸ h.1, h.2.1, fun f => ?_⟩
  let f' : ManifoldTestFunction J G :=
    ⟨f.val, contMDiff_boundarylessVectorCharts I f.contMDiff, f.hasCompactSupport⟩
  exact h.2.2 f'

end Transport

/-- Harish-Chandra's regular character theorem for the given unitary representations. -/
theorem harishChandraRegularCharacter : HarishChandraRegularCharacterStatement := by
  intro E _ _ _ H _ I _ G _ _ _ _ _ _ _ _ hclass K hK _ μ _ π
  let := boundarylessVectorCharts I G
  let := lieGroup_boundarylessVectorCharts I G
  obtain ⟨Θ, hΘ⟩ := π.exists_regularCharacterFunction_vector
    (isHarishChandraClass_boundarylessVectorCharts I hclass) hK μ
  exact ⟨Θ, π.isRegularCharacterFunction_of_vectorCharts I μ hΘ⟩

end Langlands.Archimedean
