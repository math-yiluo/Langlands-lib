import Langlands.Stabilization.Geometric.UnipotentResidual

/-! # Finite elliptic summands for the unipotent comparison -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric.CoefficientFamilies

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D) {p : ζ.Part S}

/-- The nonzero proper inputs and the nonzero residual coordinates, kept
separate even when their images in the endoscopic basis agree. -/
abbrev EllipticSummand (p : ζ.Part S) :=
  ↥(C.lowerFibre elliptic p).support ⊕ ↥(C.residualCoordinates elliptic p).support

/-- The coefficient before multiplying by the endoscopic weight. -/
def summandCoeff : C.EllipticSummand p → ℂ
  | .inl x => C.lower elliptic x.val.val.1
  | .inr j => C.residualCoordinates elliptic p j.val

/-- The distinguished term has weight one. -/
def summandWeight : C.EllipticSummand p → ℂ
  | .inl x => C.weight x.val
  | .inr _ => 1

/-- The target endoscopic basis index of each term. -/
def summandIndex : C.EllipticSummand p → D.delta p
  | .inl x => x.val.val.2
  | .inr j => j.val

theorem summandCoeff_ne_zero (x : C.EllipticSummand p) : C.summandCoeff x ≠ 0 := by
  cases x with
  | inl x => exact Finsupp.mem_support_iff.mp x.property
  | inr j => exact Finsupp.mem_support_iff.mp j.property

/-- The proper sum can be expanded over any larger finite set. This allows
zero old coefficients that arise by cancellation in the change of level. -/
theorem properSum_eq_sum (s : Finset (C.proper.Fibre p))
    (hs : ∀ x : C.proper.Fibre p, C.lower elliptic x.val.1 ≠ 0 → x ∈ s) :
    C.properSum elliptic p =
      ∑ x ∈ s, (C.weight x * C.lower elliptic x.val.1) • C.pullback x := by
  rw [properSum, CoefficientFibre.proper, Finsupp.linearCombination_apply, Finsupp.sum]
  have h : (C.lowerFibre elliptic p).support ⊆ s :=
    fun x hx => hs x (Finsupp.mem_support_iff.mp hx)
  rw [← Finset.sum_subset h (f := fun x => (C.weight x * C.lower elliptic x.val.1) •
    C.pullback x) (by
      intro x _ hx
      have hz : C.lower elliptic x.val.1 = 0 := Finsupp.notMem_support_iff.mp hx
      rw [hz, mul_zero, zero_smul])]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm, mul_smul]
  rfl

/-- Apply any linear map to the two finite sums, including a weighted
contraction to the original set of places. -/
theorem map_ellipticVector {E : Type t} [AddCommGroup E] [Module ℂ E]
    (p : ζ.Part S) (L : D.U p →ₗ[ℂ] E) :
    L (C.ellipticVector p) = ∑ x : C.EllipticSummand p,
      (C.summandWeight x * C.summandCoeff x) • L (D.B p (C.summandIndex x)) := by
  let R := C.ellipticVector p - C.properSum elliptic p
  have he : C.ellipticVector p = C.properSum elliptic p + R := (add_sub_cancel _ _).symm
  rw [he, map_add, Fintype.sum_sum_type]
  congr 1
  · rw [C.properSum_eq_sum (C.lowerFibre elliptic p).support
      (fun _ hx => Finsupp.mem_support_iff.mpr hx), map_sum]
    simp only [map_smul, summandWeight, summandCoeff, summandIndex, pullback]
    exact (Finset.sum_attach _ _).symm
  · conv_lhs => rw [← (D.B p).linearCombination_repr R, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum]
    simp only [map_smul, summandWeight, summandCoeff, summandIndex, one_mul]
    exact (Finset.sum_attach _ _).symm

variable {C}

/-- At a unipotent part, the comparison forces every nonzero residual term
to be distinguished, stable and elliptic. -/
theorem UnipotentComparison.stableSummand (hU : C.UnipotentComparison)
    (hC : C.EllipticInputs) (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hp : ζ.IsUnipotentPart S p) (j : ↥(C.residualCoordinates elliptic p).support) :
    G.toMultipleGroup.IsQuasiSplit ∧ (⟨p, j.val⟩ : D.ΔE) ∈ C.Δunip := by
  have hn : C.residualCoordinates elliptic p j.val ≠ 0 := Finsupp.mem_support_iff.mp j.property
  have h : G.toMultipleGroup.IsQuasiSplit := by
    by_contra h
    have he : C.ellipticVector p = C.properSum elliptic p := by
      apply Subtype.ext
      apply LinearMap.ext
      intro f
      exact hU.unipotentResidual hC hrec p hp f fun h' => (h h').elim
    change (D.B p).repr (C.ellipticVector p - C.properSum elliptic p) j.val ≠ 0 at hn
    simp [he] at hn
  refine ⟨h, ?_⟩
  by_contra hmem
  obtain ⟨_, _, _, _, _, _, hs⟩ := hrec C
  exact hn (hU.2 h ⟨p, j.val⟩ ⟨(hs hC).1 ⟨p, j.val⟩ hn, hp⟩ hmem)

/-- Dichotomy for the terms of the finite expansion on a unipotent part. -/
theorem UnipotentComparison.summandSource (hU : C.UnipotentComparison)
    (hC : C.EllipticInputs) (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hp : ζ.IsUnipotentPart S p) (x : C.EllipticSummand p) :
    let δ : D.ΔE := ⟨p, C.summandIndex x⟩
    (∃ a ∈ C.lowerEll, (C.proper.aux a.1).basis.admissibleΔE a.2.val ∧
      (C.proper.aux a.1).image a.2 = some δ ∧ C.summandWeight x = (C.proper.aux a.1).weight ∧
      C.summandCoeff x = C.lower elliptic a) ∨
    ∃ h : G.toMultipleGroup.IsQuasiSplit, δ ∈ C.Δunip ∧ C.summandWeight x = 1 ∧
      C.summandCoeff x = C.bEll h δ := by
  cases x with
  | inl a =>
    obtain ⟨he, ha⟩ := hC.2 a.val.val.1 (C.summandCoeff_ne_zero (p := p) (.inl a))
    exact Or.inl ⟨a.val.val.1, he, ha, a.val.property, rfl, rfl⟩
  | inr j =>
    obtain ⟨h, hj⟩ := hU.stableSummand hC hrec hp j
    exact Or.inr ⟨h, hj, rfl, rfl⟩

end Langlands.Stabilization.Geometric.CoefficientFamilies
