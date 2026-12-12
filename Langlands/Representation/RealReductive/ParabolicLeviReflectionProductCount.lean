import Langlands.Representation.RealReductive.ParabolicLeviReflectionProductClasses

/-! # The real realization quotient for noncompact imaginary reflections -/

set_option autoImplicit false

noncomputable section

open Function Multiplicative
open scoped Matrix TensorProduct

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M₀" => P.zeroLevi.identityComponent
local notation "B" => ℂ ⊗[ℝ] A

/-- The relation identifies two products when their composite is realized on
full real points of the zero Levi. -/
def IsReflectionProductRealizationSetoid {I : Type*} {h : LieSubalgebra ℝ (M₀).lieAlgebra}
    (w : I → Module.End ℝ h) (hw : Pairwise (Commute on w)) (E : Setoid (Finset I)) : Prop :=
  ∀ s t : Finset I, E.r s t ↔ P.IsRealizedZeroLeviCartanAction
    (s.noncommProd w (hw.set_pairwise ↑s) * t.noncommProd w (hw.set_pairwise ↑t))

private theorem rootReflection_sq_of_normalizedNoncompactPlane
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} {α : h →ₗ[ℝ] ℂ}
    {T : h} {U V : (M₀).lieAlgebra}
    (hUV : (M₀).IsNoncompactCartanRootPlane α U V) (hT : (α T).im = 1)
    (hBracket : ⁅U, V⁆ = (T : (M₀).lieAlgebra)) :
    (M₀).rootReflection h α * (M₀).rootReflection h α = 1 := by
  have hscale : T = (M₀).lieAlgebraTraceForm U U • (M₀).corootVector h α :=
    Subtype.ext (hBracket.symm.trans hUV.2.2.2.2)
  have hnorm := hT
  rw [hscale, map_smul, Complex.real_smul, Complex.mul_im] at hnorm
  have hpair : (α ((M₀).corootVector h α)).im ≠ 0 := by
    intro hzero
    simp [hzero] at hnorm
  apply LinearMap.ext
  intro X
  change (M₀).rootReflection h α ((M₀).rootReflection h α X) = X
  have him : (α ((M₀).rootReflection h α X)).im = -(α X).im := by
    rw [(M₀).rootReflection_apply, map_sub, map_smul]
    simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    field_simp
    ring
  rw [(M₀).rootReflection_apply, him, mul_neg, neg_smul, (M₀).rootReflection_apply,
    sub_neg_eq_add, sub_add_cancel]

set_option maxHeartbeats 800000 in
/-- The real realization quotient of commuting normalized noncompact reflections is
counted by the simultaneous coroot evaluations in a common dual torus. An individual
reflection has a lattice obstruction exactly when one of the evaluations is `-1`. -/
theorem exists_noncompactReflectionProductRealizationSetoid
    {I : Type*} [Fintype I] [DecidableEq I] {h : LieSubalgebra ℝ (M₀).lieAlgebra}
    {α : I → h →ₗ[ℝ] ℂ} {T : I → h} {U V : I → (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hCartan : (M₀).IsCompactCartan h)
    (hUV : ∀ i, (M₀).IsNoncompactCartanRootPlane (α i) (U i) (V i))
    (hT : ∀ i, (α i (T i)).im = 1)
    (hBracket : ∀ i, ⁅U i, V i⁆ = (T i : (M₀).lieAlgebra))
    (hcommute : Pairwise fun i l => ⁅U i, U l⁆ = 0) :
    let w : I → Module.End ℝ h := fun i => (M₀).rootReflection h (α i)
    ∃ (hw : Pairwise (Commute on w)) (E : Setoid (Finset I))
      (r : ℕ) (C : (Fin r → ℂˣ) →* Bˣ) (S : Matrix (Fin r) (Fin r) ℤ) (a : I → Fin r → ℤ),
      P.IsComplexLeviCartanMonomialChart h C S ∧
      (∀ i, S *ᵥ a i = -a i) ∧
      (∀ i (x : ℂˣ), (M₀).noncompactCorootCocharacter hCartan.1 (hUV i) (hT i) (hBracket i) x =
        C (fun k => x ^ a i k)) ∧
      P.IsReflectionProductRealizationSetoid w hw E ∧
      Nat.card (Quotient E) = Nat.card (fixedDualTorusCorootEvaluation S a).range ∧
      ∀ i, (M₀).HasReflectionLatticeObstruction P.zeroLevi h (α i) ↔
        ∃ d : fixedDualTorus S, fixedDualTorusCorootEvaluation S a d i = -1 := by
  intro w
  obtain ⟨hw, r, C, S, a, hchart, ha, hcoroot, hdescend⟩ :=
    P.exists_noncompactReflectionProductDescentCoordinates hR hCartan hUV hT hBracket hcommute
  have hsq (i : I) : w i * w i = 1 :=
    P.rootReflection_sq_of_normalizedNoncompactPlane (hUV i) (hT i) (hBracket i)
  obtain ⟨hrel, hcount⟩ := P.reflectionProduct_realizationClasses_card w hw hsq S a ha hdescend
  refine ⟨hw, Setoid.ker (torusCorootSubsetClass S a), r, C, S, a, hchart, ha, hcoroot,
    hrel, hcount, fun i => ?_⟩
  constructor
  · intro hobs
    have hunreal := (M₀).not_isRealizedReflection_of_hasReflectionLatticeObstruction
      P.zeroLevi h (α i) hobs
    have hnonzero : a i ∉ torusDifferenceLattice S := by
      intro hm
      have hd := (hdescend {i}).mpr (by simpa using hm)
      simp only [Finset.noncommProd_singleton] at hd
      obtain ⟨g, hg⟩ := hd
      refine hunreal ⟨g, fun X => ?_⟩
      simpa only [R.ad_apply, P.zeroLevi_toUnits_apply] using hg X
    obtain ⟨d, hd, he⟩ := (exists_fixed_dual_point_eval_eq_neg_one_iff S (a i) (ha i)).mpr hnonzero
    exact ⟨⟨d, (mem_fixedDualTorus_iff S d).mpr hd⟩, he⟩
  · rintro ⟨d, hd⟩
    obtain ⟨hC, hcentralizer, hS, hconj⟩ := hchart
    refine P.hasReflectionLatticeObstruction_of_corootCoordinates hR hCartan.1 (hUV i) (hT i)
      (hBracket i) C hC (fun t => by rw [hcentralizer]; rfl) S hS hconj (a i) (hcoroot i)
      d.val ((mem_fixedDualTorus_iff S d.val).mp d.property) ?_
    rw [← fixedDualTorusCorootEvaluation_apply S a d i, hd]
    intro he
    have hc := congrArg (fun z : ℂˣ => (z : ℂ)) he
    norm_num at hc

end Langlands.RealReductive.ParabolicPair
