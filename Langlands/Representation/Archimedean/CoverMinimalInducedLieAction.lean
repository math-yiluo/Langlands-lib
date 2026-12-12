import Langlands.Representation.Archimedean.CoverInducedCompactFrechet
import Langlands.Representation.Archimedean.CoverInducedSectionLeftDerivative
import Langlands.Representation.Archimedean.CoverInductionParameter

/-! # Infinitesimal translation in the minimal compact picture -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.RealReductive Langlands.LinearLieGroup Multiplicative
open scoped ContDiff Manifold

namespace Langlands.Archimedean

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R) (hp : IsFiniteCentralCover p)
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  (τ : P.coverM p →* (U →L[ℂ] U)) (hP : IsMinimalParabolicPair P) (ξ : P.ComplexDual)

local notation "K" => R.coverMaximalCompact p
local notation "S" => P.inducedSmooth p τ ξ
local notation "V" => InducedFamilyCompactPicture p P τ
local notation "W" => inducedFamilyKFinite p P τ
local notation "s" => inducedFamilyCompactAction p P τ

/-- The linear identification of minimal induced sections at any parameter
with the common compact picture. -/
def minimalCoverInducedCompactRestrictionEquiv : S ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective ((coverInducedCompactRestrictionEquiv p P hp τ).toLinearMap.comp
    (twistInducedSection p P τ hp hP ξ 0)) (by
      constructor
      · intro F J h
        apply P.inducedCompactRestriction_injective p hp τ ξ
        have hf := congrArg (fun v : V => v.toFun p P τ) h
        change inducedCompactRestriction p P τ 0 (twistInducedSection p P τ hp hP ξ 0 F) =
          inducedCompactRestriction p P τ 0 (twistInducedSection p P τ hp hP ξ 0 J) at hf
        simpa only [inducedCompactRestriction_twist] using hf
      · intro v
        obtain ⟨F, hF⟩ := exists_realizesInducedFamilyVector_of_minimal p P τ hp hP ξ v
        refine ⟨F, Subtype.ext ?_⟩
        exact (inducedCompactRestriction_twist p P τ hp hP ξ 0 F).trans hF)

local notation "e" => minimalCoverInducedCompactRestrictionEquiv p P hp τ hP ξ

@[simp]
theorem minimalCoverInducedCompactRestrictionEquiv_apply (F : S) (k : K) :
    e F k = F.val k :=
  congrFun (inducedCompactRestriction_twist p P τ hp hP ξ 0 F) k

/-- The parameter-dependent realization recovers the original compact value. -/
@[simp]
theorem minimalCoverInducedCompactRestrictionEquiv_symm_apply (v : V) (k : K) :
    ((e).symm v).val k = v k := by
  rw [← minimalCoverInducedCompactRestrictionEquiv_apply p P hp τ hP ξ ((e).symm v),
    LinearEquiv.apply_symm_apply]

variable [CompleteSpace U]

private def sectionLeftDifferential (X : R.lieAlgebra) : S →ₗ[ℂ] S where
  toFun := coverInducedSectionLeftDerivative p P τ (hp := hp) X
  map_add' F J := by
    apply Subtype.ext
    funext g
    exact (hasDerivAt_coverInducedSectionLeftDerivative p P τ (hp := hp) X (F + J) g).unique
      ((hasDerivAt_coverInducedSectionLeftDerivative p P τ (hp := hp) X F g).add
        (hasDerivAt_coverInducedSectionLeftDerivative p P τ (hp := hp) X J g))
  map_smul' c F := by
    apply Subtype.ext
    funext g
    exact (hasDerivAt_coverInducedSectionLeftDerivative p P τ (hp := hp) X (c • F) g).unique
      ((hasDerivAt_coverInducedSectionLeftDerivative p P τ (hp := hp) X F g).const_smul c)

private def compactLeftDifferential (X : R.lieAlgebra) : V →ₗ[ℂ] V :=
  (e).toLinearMap.comp ((sectionLeftDifferential p P hp τ ξ X).comp (e).symm.toLinearMap)

private theorem compactLeftDifferential_apply (X : R.lieAlgebra) (v : V) (k : K) :
    compactLeftDifferential p P hp τ hP ξ X v k =
      (coverInducedSectionLeftDerivative p P τ (hp := hp) X ((e).symm v)).val k :=
  minimalCoverInducedCompactRestrictionEquiv_apply p P hp τ hP ξ _ k

private theorem sectionLeftDifferential_basis {m : ℕ} (b : Module.Basis (Fin m) ℝ R.lieAlgebra)
    (X : R.lieAlgebra) (F : S) (g : E) :
    (sectionLeftDifferential p P hp τ ξ X F).val g =
      ∑ i, b.equivFun X i • (sectionLeftDifferential p P hp τ ξ (b i) F).val g := by
  let a := R.adjoint (p g⁻¹)
  let D := fun w => iteratedRightDerivative (R.coverOneParameter p) w F.val
  obtain ⟨hc, hd⟩ := sectionRightWord_spec p P τ F
  have h := coverRightWords_append_basis R p hp D hc hd (b.map a) [] (a X) [] g
  change D (a X :: []) g = ∑ i, b.equivFun X i • D (a (b i) :: []) g
  simpa only [List.nil_append, Module.Basis.map_equivFun, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Module.Basis.map_apply] using h

private theorem compactLeftDifferential_basis {m : ℕ} (b : Module.Basis (Fin m) ℝ R.lieAlgebra)
    (X : R.lieAlgebra) (v : V) :
    compactLeftDifferential p P hp τ hP ξ X v =
      ∑ i, (b.equivFun X i : ℂ) • compactLeftDifferential p P hp τ hP ξ (b i) v := by
  apply Subtype.ext
  funext k
  let ev : V →ₗ[ℂ] U := (LinearMap.proj k).comp (inducedCompactRestriction p P τ 0).range.subtype
  change ev (compactLeftDifferential p P hp τ hP ξ X v) =
    ev (∑ i, (b.equivFun X i : ℂ) • compactLeftDifferential p P hp τ hP ξ (b i) v)
  rw [map_sum]
  simp only [map_smul]
  change compactLeftDifferential p P hp τ hP ξ X v k =
    ∑ i, (b.equivFun X i : ℂ) • compactLeftDifferential p P hp τ hP ξ (b i) v k
  have real_smul (c : ℝ) (u : U) : (c : ℂ) • u = c • u :=
    (@RCLike.real_smul_eq_coe_smul ℂ U _ _ _ _ _ c u).symm
  simp only [compactLeftDifferential_apply, real_smul]
  exact sectionLeftDifferential_basis p P hp τ ξ b X ((e).symm v) k

omit [CompleteSpace U] in
private theorem sectionRealization_compact (a : K) (v : V) :
    (e).symm (s a v) = P.inducedSectionLeftTranslate p τ ξ (a : E) ((e).symm v) := by
  apply P.inducedCompactRestriction_injective p hp τ ξ
  funext k
  change ((e).symm (s a v)).val k = ((e).symm v).val (↑(a⁻¹ * k) : E)
  rw [minimalCoverInducedCompactRestrictionEquiv_symm_apply,
    minimalCoverInducedCompactRestrictionEquiv_symm_apply]
  rfl

private theorem compactLeftDifferential_compact (a : K) (X : R.lieAlgebra) (v : V) :
    s a (compactLeftDifferential p P hp τ hP ξ X v) =
      compactLeftDifferential p P hp τ hP ξ (R.adjoint (p (a : E)) X) (s a v) := by
  apply Subtype.ext
  funext k
  change compactLeftDifferential p P hp τ hP ξ X v (a⁻¹ * k) =
    compactLeftDifferential p P hp τ hP ξ (R.adjoint (p (a : E)) X) (s a v) k
  rw [compactLeftDifferential_apply, compactLeftDifferential_apply, sectionRealization_compact]
  have h₁ := hasDerivAt_coverInducedSectionLeftDerivative p P τ (hp := hp) X
    ((e).symm v) (↑(a⁻¹ * k) : E)
  have h₂ := hasDerivAt_coverInducedSectionLeftDerivative p P τ (hp := hp)
    (R.adjoint (p (a : E)) X) (P.inducedSectionLeftTranslate p τ ξ (a : E) ((e).symm v)) (k : E)
  refine h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_))
  change ((e).symm v).val (R.coverOneParameter p X (ofAdd r) * ↑(a⁻¹ * k)) =
    ((e).symm v).val ((a : E)⁻¹ *
      (R.coverOneParameter p (R.adjoint (p (a : E)) X) (ofAdd r) * (k : E)))
  rw [R.coverOneParameter_apply p hp, R.coverOneParameter_apply p hp,
    ← (R.adjoint (p (a : E))).map_smul r X, R.coverExp_adjoint p hp]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group

private theorem compactLeftDifferential_finite (X : R.lieAlgebra) (v : W) :
    compactLeftDifferential p P hp τ hP ξ X v.val ∈ W := by
  let b := Module.finBasis ℝ R.lieAlgebra
  let L := FiniteVectors.orbitSpan (s) v.val
  let : FiniteDimensional ℂ L := v.property
  let Q : Submodule ℂ V := ⨆ i, L.map (compactLeftDifferential p P hp τ hP ξ (b i))
  let : FiniteDimensional ℂ Q := Submodule.finiteDimensional_iSup _
  change Module.Finite ℂ (FiniteVectors.orbitSpan (s)
    (compactLeftDifferential p P hp τ hP ξ X v.val))
  apply Submodule.finiteDimensional_of_le (S₂ := Q)
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  change s a (compactLeftDifferential p P hp τ hP ξ X v.val) ∈ Q
  rw [compactLeftDifferential_compact, compactLeftDifferential_basis p P hp τ hP ξ b]
  apply Q.sum_mem
  intro i _
  exact Q.smul_mem _ (le_iSup (fun i => L.map (compactLeftDifferential p P hp τ hP ξ (b i))) i
    (Submodule.mem_map_of_mem (FiniteVectors.action_mem_orbitSpan (s) a v.val)))

/-- The real infinitesimal action on compact-finite minimal induction is
obtained by differentiating inverse left translation. -/
def minimalCoverInducedCompactLieOperator (X : R.lieAlgebra) : W →ₗ[ℂ] W :=
  ((compactLeftDifferential p P hp τ hP ξ (-X)).comp (W).subtype).codRestrict W
    (compactLeftDifferential_finite p P hp τ hP ξ (-X))

/-- The compact-finite Lie operator is the restriction of the differentiated section. -/
theorem minimalCoverInducedCompactLieOperator_apply (X : R.lieAlgebra) (v : W) (k : K) :
    (minimalCoverInducedCompactLieOperator p P hp τ hP ξ X v).val k =
      (coverInducedSectionLeftDerivative p P τ (hp := hp) (-X) ((e).symm v.val)).val k :=
  compactLeftDifferential_apply p P hp τ hP ξ (-X) v.val k

end Langlands.Archimedean
