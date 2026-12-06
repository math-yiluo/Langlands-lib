import Langlands.Representation.Filtration.MultiplicityFreeSubmoduleLatticeProof
import Langlands.Representation.Jacquet.LocalizationFiltrationCollapseStatement
import Langlands.Representation.Jacquet.LocalizationExactnessProof

noncomputable section

namespace Langlands.Jacquet.Localization

universe uG uV

variable {G : Type uG} [Group G]

/-- The inclusion of a filtration step into the ambient representation. -/
def filtrationStepEmbedding {A : Rep.{uV} ℂ G} (S : Subrepresentation A.ρ) :
    S.toRepresentation.IntertwiningMap A.ρ :=
  MultiplicityFreeSubmoduleLatticeProof.subtype S

private def stepInclusion {A : Rep.{uV} ℂ G} (S T : Subrepresentation A.ρ)
    (hST : S ≤ T) : S.toRepresentation.IntertwiningMap T.toRepresentation :=
  MultiplicityFreeSubmoduleLatticeProof.inclusion hST

private theorem adjacent_exact {A : Rep.{uV} ℂ G} {m : ℕ}
    (s : ObjectRepFiltration A m) (i : Fin m) :
    LinearMap.range
        (stepInclusion (s.subrepresentation i.castSucc)
          (s.subrepresentation i.succ)
          (s.monotone_subrepresentation (Nat.le_succ i.val))).toLinearMap =
      LinearMap.ker (s.gradedProjection i).hom.toLinearMap := by
  have hpzero (w : (s.subrepresentation i.succ).toSubmodule) :
      (s.gradedProjection i).hom w = 0 ↔ (w : A) ∈ s.subrepresentation i.castSucc :=
    Submodule.Quotient.mk_eq_zero _
  ext w
  change (∃ v, stepInclusion _ _ _ v = w) ↔ (s.gradedProjection i).hom w = 0
  rw [hpzero]
  constructor
  · rintro ⟨v, rfl⟩
    exact v.property
  · intro hw
    exact ⟨⟨w.val, hw⟩, Subtype.ext rfl⟩

/-- If just one graded quotient survives character localization, the inclusion and projection
from the step above it both induce bijections on localized spaces. -/
theorem localizedSurvivingStep_bijective [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsLimitOfCompactSubgroups (⊤ : Subgroup G))
    (θ : G →* ℂˣ) (hθ : IsLocallyConstant (fun g => (θ g : ℂ)))
    (A : Rep.{uV} ℂ G) (hA : IsSmooth A.ρ) {m : ℕ} (s : ObjectRepFiltration A m) (j : Fin m)
    (hvanish : ∀ i : Fin m, i ≠ j →
      Subsingleton (Coinvariants (s.gradedRepresentation i).ρ
        (⊤ : Subgroup G) (θ.comp (⊤ : Subgroup G).subtype))) :
    Function.Bijective (mapLinear (⊤ : Subgroup G) (θ.comp (⊤ : Subgroup G).subtype)
      (filtrationStepEmbedding (s.subrepresentation j.succ))) ∧
    Function.Bijective (mapLinear (⊤ : Subgroup G) (θ.comp (⊤ : Subgroup G).subtype)
      (s.gradedProjection j).hom) := by
  let U : Subgroup G := ⊤
  let η : U →* ℂˣ := θ.comp U.subtype
  have hηloc : IsLocallyConstant (fun u : U => (η u : ℂ)) :=
    hθ.comp_continuous continuous_subtype_val
  have hMU : (⊥ : Subgroup G) ≤ Subgroup.normalizer U := bot_le
  have hηinv : IsInvariant U ⊥ hMU η := by
    intro a u
    apply congrArg η
    apply Subtype.ext
    have ha : (a : G) = 1 := Subgroup.mem_bot.mp a.property
    simp [conjugate, ha]
  let C (k : Fin (m + 1)) :=
    Coinvariants (s.subrepresentation k).toRepresentation U η
  let D (i : Fin m) := Coinvariants (s.gradedRepresentation i).ρ U η
  let inc (i : Fin m) :=
    stepInclusion (s.subrepresentation i.castSucc) (s.subrepresentation i.succ)
      (s.monotone_subrepresentation (Nat.le_succ i.val))
  let f (i : Fin m) : C i.castSucc →ₗ[ℂ] C i.succ := mapLinear U η (inc i)
  let p (i : Fin m) : C i.succ →ₗ[ℂ] D i :=
    mapLinear U η (s.gradedProjection i).hom
  let a (k : Fin (m + 1)) := mapLinear U η (filtrationStepEmbedding (s.subrepresentation k))
  have hex (i : Fin m) : LinearMap.range (f i) = LinearMap.ker (p i) :=
    map_range_eq_ker U η ⊥ hMU hηinv (inc i) (s.gradedProjection i).hom
      (s.gradedProjection_surjective i) (adjacent_exact s i)
  have hoff (i : Fin m) (hij : i ≠ j) : Function.Surjective (f i) := by
    intro y
    have hy : y ∈ LinearMap.ker (p i) := (hvanish i hij).elim _ _
    rw [← hex i] at hy
    exact hy
  have hzero : Subsingleton (C 0) := by
    let : Subsingleton (s.subrepresentation 0).toSubmodule := by
      rw [s.subrepresentation_zero]
      change Subsingleton (⊥ : Submodule ℂ A)
      infer_instance
    infer_instance
  have hlow (k : Fin (m + 1)) : k ≤ j.castSucc → Subsingleton (C k) := by
    induction k using Fin.induction with
    | zero => exact fun _ => hzero
    | @succ i ih =>
        intro hi
        have hij : i < j := Fin.succ_le_castSucc_iff.mp hi
        let : Subsingleton (C i.castSucc) := ih (Fin.castSucc_le_castSucc_iff.mpr hij.le)
        refine ⟨fun x y => ?_⟩
        obtain ⟨x, rfl⟩ := hoff i hij.ne x
        obtain ⟨y, rfl⟩ := hoff i hij.ne y
        exact congrArg (f i) (Subsingleton.elim x y)
  have hhigh (k : Fin (m + 1)) : j.succ ≤ k → Function.Surjective (a k) := by
    induction k using Fin.reverseInduction with
    | last =>
        intro _
        apply map_surjective U η ⊥ hMU hηinv
        intro v
        refine ⟨⟨v, ?_⟩, rfl⟩
        rw [s.subrepresentation_last]
        trivial
    | @cast i ih =>
        intro hi x
        have hji : j < i := Fin.succ_le_castSucc_iff.mp hi
        obtain ⟨y, rfl⟩ := ih (Fin.succ_le_succ_iff.mpr hji.le) x
        obtain ⟨z, rfl⟩ := hoff i (ne_of_gt hji) y
        refine ⟨z, ?_⟩
        obtain ⟨v, rfl⟩ := mk_surjective _ U η z
        rfl
  refine ⟨⟨?_, hhigh j.succ le_rfl⟩, ⟨?_, ?_⟩⟩
  · exact map_injective_of_smooth U hG η hηloc ⊥ hMU hηinv
      (filtrationStepEmbedding (s.subrepresentation j.succ)) Subtype.val_injective hA
  · change Function.Injective (p j)
    rw [← LinearMap.ker_eq_bot, ← hex j, LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro x
    let : Subsingleton (C j.castSucc) := hlow _ le_rfl
    rw [show x = 0 from Subsingleton.elim _ _, map_zero]
    rfl
  · exact map_surjective U η ⊥ hMU hηinv (s.gradedProjection j).hom
      (s.gradedProjection_surjective j)

/-- Localize the ambient representation onto the unique surviving graded piece.
The map uses the inverse of the localized inclusion and then the localized projection. -/
def localizedSurvivingGradedEquiv [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsLimitOfCompactSubgroups (⊤ : Subgroup G))
    (θ : G →* ℂˣ) (hθ : IsLocallyConstant (fun g => (θ g : ℂ)))
    (A : Rep.{uV} ℂ G) (hA : IsSmooth A.ρ) {m : ℕ} (s : ObjectRepFiltration A m) (j : Fin m)
    (hvanish : ∀ i : Fin m, i ≠ j →
      Subsingleton (Coinvariants (s.gradedRepresentation i).ρ
        (⊤ : Subgroup G) (θ.comp (⊤ : Subgroup G).subtype))) :
    Coinvariants A.ρ (⊤ : Subgroup G) (θ.comp (⊤ : Subgroup G).subtype) ≃ₗ[ℂ]
      Coinvariants (s.gradedRepresentation j).ρ
        (⊤ : Subgroup G) (θ.comp (⊤ : Subgroup G).subtype) :=
  let U : Subgroup G := ⊤
  let η := θ.comp U.subtype
  let h := localizedSurvivingStep_bijective hG θ hθ A hA s j hvanish
  (LinearEquiv.ofBijective (mapLinear U η (filtrationStepEmbedding (s.subrepresentation j.succ)))
    h.1).symm.trans (LinearEquiv.ofBijective (mapLinear U η (s.gradedProjection j).hom) h.2)

/-- On a vector in the surviving upper step, localization is represented by graded projection. -/
theorem localizedSurvivingGradedEquiv_mk [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsLimitOfCompactSubgroups (⊤ : Subgroup G))
    (θ : G →* ℂˣ) (hθ : IsLocallyConstant (fun g => (θ g : ℂ)))
    (A : Rep.{uV} ℂ G) (hA : IsSmooth A.ρ) {m : ℕ} (s : ObjectRepFiltration A m) (j : Fin m)
    (hvanish : ∀ i : Fin m, i ≠ j →
      Subsingleton (Coinvariants (s.gradedRepresentation i).ρ
        (⊤ : Subgroup G) (θ.comp (⊤ : Subgroup G).subtype)))
    (v : (s.subrepresentation j.succ).toSubmodule) :
    localizedSurvivingGradedEquiv hG θ hθ A hA s j hvanish (mk A.ρ _ _ v.val) =
      mk (s.gradedRepresentation j).ρ _ _ ((s.gradedProjection j).hom v) := by
  let U : Subgroup G := ⊤
  let η := θ.comp U.subtype
  have h := localizedSurvivingStep_bijective hG θ hθ A hA s j hvanish
  let e := LinearEquiv.ofBijective
    (mapLinear U η (filtrationStepEmbedding (s.subrepresentation j.succ))) h.1
  change mapLinear U η (s.gradedProjection j).hom
    (e.symm (e (mk (s.subrepresentation j.succ).toRepresentation U η v))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- Finite induction on the actual localized adjacent short exact sequences. -/
theorem filtrationCollapse : FiltrationCollapseStatement.{uG, uV} := by
  intro G _ _ _ hG θ hθ A hA m s j hvanish
  exact ⟨localizedSurvivingGradedEquiv hG θ hθ A hA s j hvanish⟩

end Langlands.Jacquet.Localization
