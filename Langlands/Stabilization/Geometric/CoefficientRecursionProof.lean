import Langlands.Stabilization.Geometric.CoefficientRecursion

/-! # Proof of the geometric coefficient recursion -/

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric
namespace CoefficientFamilies

open GeometricRange CoefficientFibre

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

private theorem rank_lt {H : GlobalKGroup F} (h : H.Smaller G) :
    H.inductionRank < G.inductionRank := by
  unfold GlobalKGroup.inductionRank
  rcases h H.nonempty.some G.nonempty.some with hlt | ⟨heq, hH, hG⟩
  · split_ifs <;> omega
  · rw [ite_eq_left hH, ite_eq_right hG, heq]
    omega

private theorem transfer_apply (p : ζ.Part V) (δ : D.delta p) (γ : D.gamma p) :
    D.transfer ⟨p, δ⟩ ⟨p, γ⟩ = (D.A p).repr (D.B p δ) γ :=
  Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p) ((D.A p).repr (D.B p δ)) γ

private theorem inverse_apply (p : ζ.Part V) (γ : D.gamma p) (δ : D.delta p) :
    D.inverse ⟨p, γ⟩ ⟨p, δ⟩ = (D.B p).repr (D.A p γ) δ :=
  Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p) ((D.B p).repr (D.A p γ)) δ

private theorem change_coordinates {M I J : Type*} [AddCommGroup M] [Module ℂ M]
    (A : Module.Basis I ℂ M) (B : Module.Basis J ℂ M) (a : I →₀ ℂ) (j : J) :
    B.repr (A.repr.symm a) j = ∑ i ∈ a.support, a i * B.repr (A i) j := by
  simp only [A.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

variable (C : CoefficientFamilies.{u,v,w,r} D)

private theorem proper_apply (k : GeometricRange) (p : ζ.Part V) {I : Type*}
    (A : Module.Basis I ℂ (D.U p)) (i : I) :
    A.repr (C.properSum k p) i =
      ∑ x ∈ (C.lowerFibre k p).support,
        C.weight x * C.lower k x.val.1 * A.repr (D.B p x.val.2) i := by
  simp only [properSum, CoefficientFibre.proper, pullback, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_left_comm, ← mul_assoc]
  rfl

private theorem expansion_eq (k : GeometricRange) (p : ζ.Part V)
    (b : D.delta p →₀ ℂ) (γ : D.gamma p) :
    endoscopicCoeff (D.A p) (D.B p) (C.properSum k p) b
      (decide G.toMultipleGroup.IsQuasiSplit) γ = C.expanded k p b γ := by
  by_cases h : G.toMultipleGroup.IsQuasiSplit
  · simp only [endoscopicCoeff, expanded, h, decide_true, ite_true, map_add,
      Finsupp.add_apply, C.proper_apply, change_coordinates, transfer_apply]
  · simp only [endoscopicCoeff, expanded, h, decide_false, Bool.false_eq_true,
      ite_false, add_zero, C.proper_apply, transfer_apply]

private theorem inverse_eq (k : GeometricRange) (p : ζ.Part V) (δ : D.delta p) :
    C.residualCoordinates k p δ =
      (∑ γ ∈ (C.invariant k p).support,
        C.invariant k p γ * D.inverse ⟨p, γ⟩ ⟨p, δ⟩) -
      ∑ x ∈ (C.lowerFibre k p).support,
        C.weight x * C.lower k x.val.1 * Finsupp.single x.val.2 (1 : ℂ) δ := by
  simp only [residualCoordinates, stableCoeff, CoefficientFibre.residual, map_sub, Finsupp.sub_apply,
    change_coordinates, C.proper_apply, Module.Basis.repr_self, inverse_apply]

private theorem quasi_split (h : G.toMultipleGroup.IsQuasiSplit) (k : GeometricRange)
    (p : ζ.Part V) :
    C.endoscopicCoordinates k p = C.invariant k p ∧
    ∀ b, (∀ γ, C.expanded k p b γ = C.invariant k p γ) ↔ b = C.residualCoordinates k p := by
  have hu (b : D.delta p →₀ ℂ) :
      endoscopicCoeff (D.A p) (D.B p) (C.properSum k p) b
        (decide G.toMultipleGroup.IsQuasiSplit) = C.invariant k p ↔
        b = C.residualCoordinates k p := by
    simp only [endoscopicCoeff, residualCoordinates, stableCoeff, CoefficientFibre.residual,
      h, decide_true, ite_true]
    rw [← (D.A p).repr.eq_symm_apply, add_comm, ← eq_sub_iff_add_eq,
      (D.B p).repr.symm_apply_eq]
  refine ⟨(hu _).2 rfl, fun b => ?_⟩
  rw [← hu b, Finsupp.ext_iff]
  simp only [C.expansion_eq]

private theorem elliptic_subset : D.Γell ⊆ C.ΓEell := by
  rintro ⟨p, γ⟩ hγ
  by_contra hn
  have h := change_coordinates (D.B p) (D.A p) ((D.B p).repr (D.A p γ)) γ
  rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h
  apply one_ne_zero (α := ℂ)
  refine h.trans (Finset.sum_eq_zero fun δ hδ => ?_)
  have hd : (⟨p, δ⟩ : D.ΔE) ∈ C.ΔEell := by
    left
    exact ⟨⟨p, γ⟩, hγ, by rw [inverse_apply]; exact Finsupp.mem_support_iff.mp hδ⟩
  have hz : D.transfer ⟨p, δ⟩ ⟨p, γ⟩ = 0 :=
    Classical.byContradiction fun hne => hn ⟨⟨p, δ⟩, hd, hne⟩
  rw [transfer_apply] at hz
  rw [hz, mul_zero]

private theorem residual_support (h : C.EllipticInputs) (δ : D.ΔE)
    (hδ : C.residualCoordinates elliptic δ.1 δ.2 ≠ 0) : δ ∈ C.ΔEell := by
  obtain ⟨p, δ⟩ := δ
  by_contra hn
  apply hδ
  change C.residualCoordinates elliptic p δ = 0
  rw [C.inverse_eq, sub_eq_zero]
  refine Eq.trans (Finset.sum_eq_zero fun γ hγ => ?_)
    (Finset.sum_eq_zero fun x hx => ?_).symm
  · have he := (h.1 ⟨p, γ⟩ (Finsupp.mem_support_iff.mp hγ)).1
    have hz : D.inverse ⟨p, γ⟩ ⟨p, δ⟩ = 0 :=
      Classical.byContradiction fun hne => hn (Or.inl ⟨⟨p, γ⟩, he, hne⟩)
    exact mul_eq_zero_of_right _ hz
  · have he := (h.2 x.val.1 (Finsupp.mem_support_iff.mp hx)).1
    have hn' : δ ≠ x.val.2 := by
      intro heq
      subst δ
      exact hn (Or.inr ⟨x.val.1, he, x.property⟩)
    exact mul_eq_zero_of_right _ (Finsupp.single_eq_of_ne hn')

private theorem endoscopic_support (h : C.EllipticInputs) (γ : D.Γ)
    (hγ : C.aEndEll γ ≠ 0) : γ ∈ C.ΓEell := by
  obtain ⟨p, γ⟩ := γ
  by_contra hn
  have hz (δ : D.delta p) (hd : (⟨p, δ⟩ : D.ΔE) ∈ C.ΔEell) :
      D.transfer ⟨p, δ⟩ ⟨p, γ⟩ = 0 :=
    Classical.byContradiction fun hne => hn ⟨⟨p, δ⟩, hd, hne⟩
  apply hγ
  change C.endoscopicCoordinates elliptic p γ = 0
  unfold endoscopicCoordinates
  rw [C.expansion_eq]
  unfold expanded
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun x hx => ?_) ?_).trans (zero_add 0)
  · have he := (h.2 x.val.1 (Finsupp.mem_support_iff.mp hx)).1
    exact mul_eq_zero_of_right _ (hz _ (Or.inr ⟨x.val.1, he, x.property⟩))
  · split
    · refine Finset.sum_eq_zero fun δ hδ => mul_eq_zero_of_right _ (hz δ ?_)
      exact C.residual_support h ⟨p, δ⟩ (Finsupp.mem_support_iff.mp hδ)
    · rfl

end CoefficientFamilies

open CoefficientFamilies

theorem coefficientRecursion : CoefficientRecursionStatement.{u,v,w,r} := by
  intro F _ _ G Z ζ V T D C
  refine ⟨fun e => rank_lt (C.proper.aux e).smaller, ?_, fun k p γ => C.expansion_eq k p _ γ,
    C.inverse_eq, C.quasi_split, C.elliptic_subset,
    fun h => ⟨C.residual_support h, C.endoscopic_support h⟩⟩
  intro h p x f f' hm
  have he := (h x.val.1.1).2 f f' hm x.val.1.2
  rw [x.property] at he
  exact he.symm

end Langlands.Stabilization.Geometric
