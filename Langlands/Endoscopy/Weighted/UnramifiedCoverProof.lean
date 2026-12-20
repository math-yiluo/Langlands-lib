import Langlands.Endoscopy.Weighted.UnramifiedCover

/-! # Pinned groups and derived covers over a finite quotient: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory LocalDuality Nonstandard

/-- Composing a based action with a surjective homomorphism does not change
its fixed centre. -/
theorem pinnedFixedCentre_comp_surjective {G Γ : Type*} [Group G] [Group Γ]
    (D : BasedDatum.{0,0,0}) (s : Γ →* basedAutomorphisms D.datum D.base) (p : G →* Γ)
    (hp : Function.Surjective p) :
    pinnedFixedCentre D (s.comp p) = pinnedFixedCentre D s := by
  ext κ
  refine and_congr Iff.rfl ⟨fun h γ => ?_, fun h σ => h (p σ)⟩
  obtain ⟨σ, rfl⟩ := hp γ
  exact h σ

/-- A based automorphism maps the simple indices onto themselves. -/
theorem indexEquiv_image_simple (D : BasedDatum.{0,0,0})
    (a : basedAutomorphisms D.datum D.base) :
    a.val.indexEquiv '' D.simple = D.simple := by
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (a.property j).mp hj
  · intro hi
    refine ⟨a.val.indexEquiv.symm i, ?_, Equiv.apply_symm_apply _ _⟩
    exact (a.property _).mpr (by rw [Equiv.apply_symm_apply]; exact hi)

/-- The fixed centre, the simple roots and the derived covers of pinnings
whose star action factors through an unramified quotient. -/
theorem unramifiedCover (k Γ : Type) [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ] :
    UnramifiedCoverStatement k Γ := by
  intro π M μ m
  cases m with
  | ofPin d ρ star =>
  refine ⟨?_, fun γ => indexEquiv_image_simple _ (ρ γ), ?_⟩
  · show pinnedFixedCentre d.datum (pinningStar d.pin) = pinnedFixedCentre d.datum ρ
    rw [← star]
    exact pinnedFixedCentre_comp_surjective _ ρ π.proj π.surj
  · intro A α a f e j hc
    cases a with
    | ofPin c α star' =>
    have hc' : IsDiagramLieCover c.pin d.pin f e j := hc
    refine ⟨hc'.coroots, fun γ y => ?_⟩
    obtain ⟨σ, rfl⟩ := π.surj γ
    have h := hc'.star σ y
    rw [← star, ← star'] at h
    exact h

end Langlands.Endoscopy.Weighted
