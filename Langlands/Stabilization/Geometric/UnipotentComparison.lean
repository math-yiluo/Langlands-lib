import Langlands.Stabilization.Geometric.CentralJordan
import Langlands.Stabilization.Geometric.EmptyUnramifiedProduct

/-! # From unipotent coefficients to the elliptic comparison -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

namespace GlobalCentralTorus.UnramifiedProduct

variable [DecidableEq (Place F)] (D : DistributionBasis ζ S T) (C : CoefficientFamilies.{u,v,w,r} D)

private theorem singleton_of_mem {s : Set (Z.unramifiedClasses S S)}
    (h : emptyClass Z S ∈ s) : s = {emptyClass Z S} := by
  ext k
  rw [emptyClass_unique k]
  simp [h]

theorem aUnipS_emptyUnit (α : D.Γ) (hα : α ∈ D.ΓellUnip) :
    (emptyIndexed D).aUnipS C (emptyUnit D) α = C.aEll α := by
  have hk : emptyClass Z S ∈ (empty D).unipotentClasses :=
    ⟨α, α, by rw [(emptyIndexed D).pair_eq, emptyIndexed_product]; simp, hα⟩
  rw [Indexed.aUnipS, singleton_of_mem hk, finsum_mem_singleton,
    unramifiedOrbital_emptyUnit, mul_one, emptyIndexed_product]

theorem aEndUnipS_emptyUnit (α : D.Γ) (hα : α ∈ C.ΓEunip) :
    (emptyIndexed D).aEndUnipS C (emptyUnit D) α = C.aEndEll α := by
  have hk : emptyClass Z S ∈ (emptyIndexed D).endoscopicUnipotentClasses C := ⟨α, hα⟩
  rw [Indexed.aEndUnipS, singleton_of_mem hk, finsum_mem_singleton,
    unramifiedOrbital_emptyUnit, mul_one, emptyIndexed_product]

theorem bUnipS_emptyUnit (h : G.toMultipleGroup.IsQuasiSplit) (β : D.ΔE) (hβ : β ∈ C.ΔEunip) :
    (emptyIndexed D).bUnipS C h (emptyUnit D) β = C.bEll h β := by
  let l₀ : (emptyIndexed D).Stable := emptyClass Z S
  have hk : (emptyIndexed D).endoscopicStableUnipotentClasses C = {l₀} :=
    singleton_of_mem (s := (emptyIndexed D).endoscopicStableUnipotentClasses C) ⟨β, hβ⟩
  rw [Indexed.bUnipS, hk, finsum_mem_singleton,
    stableUnramifiedOrbital_emptyUnit, mul_one, emptyIndexed_productE]

end GlobalCentralTorus.UnramifiedProduct

open GlobalCentralTorus.UnramifiedProduct

namespace CoefficientFamilies

variable {D : DistributionBasis ζ S T} (C : CoefficientFamilies.{u,v,w,r} D)

/-- The two unipotent conclusions of STF III §9 at the original set of places. -/
def UnipotentComparison : Prop :=
  (∀ α ∈ C.ΓEunip, C.aEndEll α = C.aEll α) ∧
  ∀ h, ∀ β ∈ C.ΔEunip, β ∉ C.Δunip → C.bEll h β = 0

variable [DecidableEq (Place F)] {Q : GlobalCentre G} {hT : Q.TranslationInvariant Z S T.space}
    (J : D.CentralJordan Q hT)

/-- The coefficient inputs of STF II Proposition 2.1(a) and the central case
of Corollary 2.2(a), at `V = S`, together with closure of the extended range
under removal of the central part. -/
structure InvariantDescent : Prop where
  unip : ∀ z, ∀ α ∈ D.Γunip, J.translate z α ∈ C.ΓEell → α ∈ C.ΓEell
  noncentral : ∀ e ∈ C.ΓEell, D.admissibleΓ e → ¬ J.IsCentral e →
    (emptyIndexed D).aEndEllS C (emptyUnit D) e =
      D.Γell.indicator ((emptyIndexed D).aEllS C (emptyUnit D)) e
  central : ∀ z, ∀ α ∈ C.ΓEunip, D.admissibleΓ (J.translate z α) →
    (emptyIndexed D).aEndEllS C (emptyUnit D) (J.translate z α) -
      D.Γell.indicator ((emptyIndexed D).aEllS C (emptyUnit D)) (J.translate z α) =
    (emptyIndexed D).aEndUnipS C (emptyUnit D) α -
      D.Γell.indicator ((emptyIndexed D).aUnipS C (emptyUnit D)) α

/-- The corresponding inputs of STF II Proposition 2.1(b) and Corollary 2.2(b)
for a quasi-split group. -/
structure StableDescent (h : G.toMultipleGroup.IsQuasiSplit) : Prop where
  unip : ∀ z, ∀ β ∈ D.ΔEunip, J.translateE z β ∈ C.ΔEell → β ∈ C.ΔEell
  noncentral : ∀ d ∈ C.ΔEell, D.admissibleΔE d → d ∉ D.Δ → ¬ J.IsCentralE d →
    (emptyIndexed D).bEllS C h (emptyUnit D) d = 0
  central : ∀ z, ∀ β ∈ C.ΔEunip, D.admissibleΔE (J.translateE z β) → J.translateE z β ∉ D.Δ →
    (emptyIndexed D).bEllS C h (emptyUnit D) (J.translateE z β) =
      (emptyIndexed D).bUnipS C h (emptyUnit D) β

variable {C J}

private theorem invariant_indicator (hC : C.EllipticInputs) (e : D.Γ) :
    D.Γell.indicator ((emptyIndexed D).aEllS C (emptyUnit D)) e = C.aEll e := by
  by_cases he : e ∈ D.Γell
  · rw [Set.indicator_of_mem he, aEllS_emptyUnit D C e he]
  · rw [Set.indicator_of_notMem he]
    exact (not_ne_iff.mp (fun h => he (hC.1 e h).1)).symm

private theorem unipotent_indicator (hC : C.EllipticInputs) (α : D.Γ) (hα : α ∈ D.Γunip) :
    D.Γell.indicator ((emptyIndexed D).aUnipS C (emptyUnit D)) α = C.aEll α := by
  by_cases he : α ∈ D.Γell
  · rw [Set.indicator_of_mem he, aUnipS_emptyUnit D C α ⟨he, hα⟩]
  · rw [Set.indicator_of_notMem he]
    exact (not_ne_iff.mp (fun h => he (hC.1 α h).1)).symm

/-- Descent at equal place sets, including the case of archimedean places alone. -/
theorem UnipotentComparison.ellipticComparison (hU : C.UnipotentComparison)
    (hC : C.EllipticInputs) (hI : C.InvariantDescent J) (hB : ∀ h, C.StableDescent J h)
    (hτ : G.toMultipleGroup.IsQuasiSplit → ∀ z, ∀ f ∈ D.stablyNull,
      Q.classTranslate T hT z f ∈ D.stablyNull) : C.EllipticComparison := by
  constructor
  · intro e he had
    rw [← aEndEllS_emptyUnit D C e he, ← invariant_indicator hC e]
    by_cases hc : J.IsCentral e
    · obtain ⟨z, α, hu, rfl⟩ := hc
      have hα : α ∈ C.ΓEunip := ⟨hI.unip z α hu he, hu⟩
      apply sub_eq_zero.mp
      rw [hI.central z α hα had, aEndUnipS_emptyUnit D C α hα,
        unipotent_indicator hC α hu, hU.1 α hα, sub_self]
    · exact hI.noncentral e he had hc
  · intro h d hd had hne
    have hn : d ∉ D.Δ := fun hδ => hne ⟨hd, hδ⟩
    rw [← bEllS_emptyUnit D C h d hd]
    by_cases hc : J.IsCentralE d
    · obtain ⟨z, β, hu, rfl⟩ := hc
      have hβ : β ∈ C.ΔEunip := ⟨(hB h).unip z β hu hd, hu⟩
      rw [(hB h).central z β hβ had hn, bUnipS_emptyUnit D C h β hβ]
      apply hU.2 h β hβ
      intro hs
      apply hn
      intro f hf
      rw [LinearMap.mem_ker, J.endoscopic_translateE z β f hu]
      exact hs.1.2 (hτ h z f hf)
    · exact (hB h).noncentral d hd had hn hc

end CoefficientFamilies

end Langlands.Stabilization.Geometric
