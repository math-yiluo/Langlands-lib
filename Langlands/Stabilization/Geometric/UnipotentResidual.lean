import Langlands.Stabilization.Geometric.UnipotentComparison
import Langlands.Stabilization.Geometric.CoefficientRecursion
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks

/-! # A distribution criterion on the unipotent part -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientFamilies

open GeometricRange CoefficientFibre

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D)

/-- The distribution with the ordinary elliptic coefficients in a single part. -/
def ellipticVector (p : ζ.Part S) : D.U p := (D.A p).repr.symm (C.invariant elliptic p)

/-- On the identity part the elliptic residual is zero for non-quasi-split
`G`, and stable for quasi-split `G`. The tests are unrestricted by admissibility. -/
def UnipotentResidual : Prop :=
  ∀ p, ζ.IsUnipotentPart S p → ∀ f : T.space,
    (G.toMultipleGroup.IsQuasiSplit → f ∈ D.stablyNull) →
    (C.ellipticVector p).val f = (C.properSum elliptic p).val f

variable {C}

private theorem residual_eq (p : ζ.Part S) :
    C.residualCoordinates elliptic p =
      (D.B p).repr (C.ellipticVector p - C.properSum elliptic p) := rfl

private theorem endoscopic_eq_of_quasiSplit (h : G.toMultipleGroup.IsQuasiSplit) (p : ζ.Part S) :
    C.endoscopicCoordinates elliptic p = C.invariant elliptic p := by
  rw [endoscopicCoordinates, endoscopicCoeff, ite_eq_left (decide_eq_true h), residual_eq,
    LinearEquiv.symm_apply_apply, add_sub_cancel, ellipticVector, LinearEquiv.apply_symm_apply]

private theorem endoscopic_eq_of_not_quasiSplit (h : ¬ G.toMultipleGroup.IsQuasiSplit)
    (p : ζ.Part S) :
    C.endoscopicCoordinates elliptic p = (D.A p).repr (C.properSum elliptic p) := by
  simp only [endoscopicCoordinates, endoscopicCoeff, decide_eq_false h, Bool.false_eq_true,
    ite_false, add_zero]

theorem UnipotentResidual.unipotentComparison (hR : C.UnipotentResidual)
    (hspan : G.toMultipleGroup.IsQuasiSplit → D.StableSpan) : C.UnipotentComparison := by
  constructor
  · rintro ⟨p, a⟩ ha
    change C.endoscopicCoordinates elliptic p a = C.invariant elliptic p a
    by_cases h : G.toMultipleGroup.IsQuasiSplit
    · rw [endoscopic_eq_of_quasiSplit h]
    · have hp : ζ.IsUnipotentPart S p := (D.mem_Γunip_iff_part _).mp ha.2
      have he : C.ellipticVector p = C.properSum elliptic p := by
        apply Subtype.ext
        exact LinearMap.ext (fun f => hR p hp f (fun hs => (h hs).elim))
      rw [endoscopic_eq_of_not_quasiSplit h, ← he, ellipticVector, LinearEquiv.apply_symm_apply]
  · rintro h ⟨p, b⟩ hb hne
    have hδ : (⟨p, b⟩ : D.ΔE) ∉ D.Δ := fun hd => hne ⟨⟨hb.1, hd⟩, hb.2⟩
    let R := C.ellipticVector p - C.properSum elliptic p
    have hst : D.stablyNull ≤ LinearMap.ker R.val := by
      intro f hf
      exact sub_eq_zero.mpr (hR p hb.2 f (fun _ => hf))
    let coord := (Finsupp.lapply b : (D.delta p →₀ ℂ) →ₗ[ℂ] ℂ).comp (D.B p).repr.toLinearMap
    have hle : Submodule.span ℂ (D.B p '' {i | (⟨p, i⟩ : D.ΔE) ∈ D.Δ}) ≤
        LinearMap.ker coord := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      have hne' : i ≠ b := by rintro rfl; exact hδ hi
      change (D.B p).repr (D.B p i) b = 0
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne'.symm]
    exact hle ((hspan h p R).mp hst)

/-- The support bounds of the coefficient recursion give the converse.
No admissible test restriction or stable span hypothesis is needed for this direction. -/
theorem UnipotentComparison.unipotentResidual (hU : C.UnipotentComparison)
    (hC : C.EllipticInputs) (hrec : CoefficientRecursionStatement.{u,v,w,r}) :
    C.UnipotentResidual := by
  intro p hp f hf
  obtain ⟨_, _, _, _, _, hsub, hs⟩ := hrec C
  obtain ⟨hres, hend⟩ := hs hC
  by_cases h : G.toMultipleGroup.IsQuasiSplit
  · let R := C.ellipticVector p - C.properSum elliptic p
    have hz (i : D.delta p) (hi : i ∈ ((D.B p).repr R).support) : (D.B p i).val f = 0 := by
      have hnon : C.residualCoordinates elliptic p i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hβ : (⟨p, i⟩ : D.ΔE) ∈ C.ΔEunip := ⟨hres ⟨p, i⟩ hnon, hp⟩
      have hmem : (⟨p, i⟩ : D.ΔE) ∈ C.Δunip := by
        by_contra hn
        exact hnon (hU.2 h _ hβ hn)
      exact hmem.1.2 (hf h)
    apply sub_eq_zero.mp
    change R.val f = 0
    let ev : D.U p →ₗ[ℂ] ℂ := (LinearMap.applyₗ f).comp (D.U p).subtype
    change ev R = 0
    conv_lhs => rw [← (D.B p).linearCombination_repr R, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul, show ev (D.B p i) = 0 from hz i hi, smul_zero]
  · have he : C.endoscopicCoordinates elliptic p = C.invariant elliptic p := by
      ext i
      have hu : (⟨p, i⟩ : D.Γ) ∈ D.Γunip := (D.mem_Γunip_iff_part _).mpr hp
      by_cases hi : (⟨p, i⟩ : D.Γ) ∈ C.ΓEell
      · exact hU.1 _ ⟨hi, hu⟩
      · exact (not_ne_iff.mp (fun hn => hi (hend ⟨p, i⟩ hn))).trans
          (not_ne_iff.mp (fun hn => hi (hsub (hC.1 ⟨p, i⟩ hn).1))).symm
    rw [endoscopic_eq_of_not_quasiSplit h] at he
    rw [ellipticVector, ← he, LinearEquiv.symm_apply_apply]

end Langlands.Stabilization.Geometric.CoefficientFamilies
