import Langlands.Stabilization.Geometric.AdmissibleCoefficientRange
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates

/-! # Descent and finiteness in the equal-level geometric formulas -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientFamilies

open GeometricRange GlobalCentralTorus.UnramifiedProduct

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D)

private theorem finite_on_unipotent (a : ∀ p, D.gamma p →₀ ℂ) (s : Set D.Γ)
    (hs : s ⊆ D.Γunip) (b : D.Γ → ℂ) (hb : ∀ γ ∈ s, b γ = a γ.1 γ.2) (f : T.space) :
    (s ∩ Function.support fun γ => b γ * D.invariant γ f).Finite := by
  rcases s.eq_empty_or_nonempty with h | ⟨γ, hγ⟩
  · simp [h]
  have hp := (D.mem_Γunip_iff_part γ).mp (hs hγ)
  refine ((a γ.1).support.finite_toSet.image (Sigma.mk γ.1 : D.gamma γ.1 → D.Γ)).subset ?_
  rintro ⟨q,j⟩ ⟨hj,hne⟩
  have hq : q = γ.1 := ((D.mem_Γunip_iff_part _).mp (hs hj)).unique hp
  subst q
  refine ⟨j, Finsupp.mem_support_iff.mpr ?_, rfl⟩
  rw [← show b ⟨γ.1, j⟩ = a γ.1 j from hb _ hj]
  exact left_ne_zero_of_mul hne

variable [DecidableEq (Place F)]

theorem finite_unipotent (f : T.space) :
    (D.ΓellUnip ∩ Function.support fun α =>
      (emptyIndexed D).aUnipS C (emptyUnit D) α * D.invariant α f).Finite :=
  finite_on_unipotent (C.invariant elliptic) _ Set.inter_subset_right _
    (aUnipS_emptyUnit D C) f

theorem finite_endoscopic_unipotent (f : T.space) :
    (C.ΓEunip ∩ Function.support fun α =>
      (emptyIndexed D).aEndUnipS C (emptyUnit D) α * D.invariant α f).Finite :=
  finite_on_unipotent (C.endoscopicCoordinates elliptic) _ Set.inter_subset_right _
    (aEndUnipS_emptyUnit D C) f

theorem finite_elliptic (f : T.space) (hf : (Function.support (C.invariantTerm elliptic f)).Finite) :
    (D.Γell ∩ Function.support fun γ =>
      (emptyIndexed D).aEllS C (emptyUnit D) γ * D.invariant γ f).Finite := by
  refine hf.subset ?_
  rintro γ ⟨hγ, h⟩
  rw [Function.mem_support, aEllS_emptyUnit D C γ hγ] at h
  exact h

theorem finite_endoscopic_elliptic (f : T.space)
    (hf : (Function.support (C.endoscopicTerm elliptic f)).Finite) :
    (C.ΓEell ∩ Function.support fun γ =>
      (emptyIndexed D).aEndEllS C (emptyUnit D) γ * D.invariant γ f).Finite := by
  refine hf.subset ?_
  rintro γ ⟨hγ, h⟩
  rw [Function.mem_support, aEndEllS_emptyUnit D C γ hγ] at h
  exact h

theorem finite_stable_elliptic (h : G.toMultipleGroup.IsQuasiSplit) (f : T.space)
    (hf : (Function.support (C.residualTerm elliptic f)).Finite) :
    (C.ΔEell ∩ Function.support fun δ =>
      (emptyIndexed D).bEllS C h (emptyUnit D) δ * D.endoscopic δ f).Finite := by
  refine hf.subset ?_
  rintro δ ⟨hδ, hn⟩
  rw [Function.mem_support, bEllS_emptyUnit D C h δ hδ] at hn
  exact hn

variable {Q : GlobalCentre G} {hT : Q.TranslationInvariant Z S T.space} (J : D.CentralJordan Q hT)

/-- The STF II inputs on admissible indices, with support and translation
conditions needed to use them in the whole elliptic sum. -/
structure EqualLevelDescent : Prop where
  elliptic : C.EllipticInputs
  parts : C.AdmissibleParts
  invariant : C.InvariantDescent J
  stable : ∀ h, C.StableDescent J h
  translate : ∀ z, ∀ α ∈ C.ΓEunip, J.translate z α ∈ C.ΓEell ∧ D.admissibleΓ (J.translate z α)
  translateE : G.toMultipleGroup.IsQuasiSplit → ∀ z, ∀ β ∈ C.ΔEunip,
    J.translateE z β ∈ C.ΔEell ∧ D.admissibleΔE (J.translateE z β)

namespace EqualLevelDescent

variable {C J}

theorem invariant_noncentral (H : C.EqualLevelDescent J) (γ : D.Γ)
    (hγ : γ ∈ C.ΓEell) (hn : ¬ J.IsCentral γ) :
    (emptyIndexed D).aEndEllS C (emptyUnit D) γ =
      D.Γell.indicator ((emptyIndexed D).aEllS C (emptyUnit D)) γ := by
  rcases H.parts γ.1 with ha | hz
  · exact H.invariant.noncentral γ hγ (ha.1 γ.2) hn
  rw [aEndEllS_emptyUnit D C γ hγ, aEndEll, (C.zero_part hz).1, Finsupp.zero_apply]
  by_cases he : γ ∈ D.Γell
  · rw [Set.indicator_of_mem he, aEllS_emptyUnit D C γ he, aEll, hz.1, Finsupp.zero_apply]
  · rw [Set.indicator_of_notMem he]

theorem stable_noncentral (H : C.EqualLevelDescent J) (h : G.toMultipleGroup.IsQuasiSplit)
    (δ : D.ΔE) (hδ : δ ∈ C.ΔEell) (hs : δ ∉ D.Δ) (hn : ¬ J.IsCentralE δ) :
    (emptyIndexed D).bEllS C h (emptyUnit D) δ = 0 := by
  rcases H.parts δ.1 with ha | hz
  · exact (H.stable h).noncentral δ hδ (ha.2 δ.2) hs hn
  rw [bEllS_emptyUnit D C h δ hδ, bEll, (C.zero_part hz).2, Finsupp.zero_apply]

end EqualLevelDescent
end Langlands.Stabilization.Geometric.CoefficientFamilies
