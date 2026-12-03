import Langlands.Representation.Filtration.CentralCharacterHom

/-! # Central characters of an invariant subspace of a split filtration -/

noncomputable section

open Polynomial

namespace Langlands.CentralCharacterSplitting

universe uK uG uV uW

open CentralEigenspaceSplitting

variable {k : Type uK} [Field k] [Infinite k] {G : Type uG} [Group G]
  {A : Rep.{uV} k G} {n : ℕ} (s : ObjectRepFiltration A n)
  (χ : Fin n → Subgroup.center G →* kˣ) (hχ : Function.Injective χ)
  (hgr : ∀ (i : Fin n) (z : Subgroup.center G) (v : s.gradedRepresentation i),
    (s.gradedRepresentation i).ρ (z : G) v = (χ i z : k) • v)

include hχ hgr in
/-- The projection onto a central character space followed by its identification
with the actual graded quotient. -/
def centralGradedProjection (i : Fin n) : A.ρ.IntertwiningMap (s.gradedRepresentation i).ρ :=
  let e := Classical.choice ((splitting_of_distinct_centralCharacters s χ hχ hgr).1 i)
  e.toIntertwiningMap.comp (centralProjection s χ hχ hgr i)

include hχ hgr in
theorem centralGradedProjection_surjective (i : Fin n) :
    Function.Surjective (centralGradedProjection s χ hχ hgr i) := by
  let e := Classical.choice ((splitting_of_distinct_centralCharacters s χ hχ hgr).1 i)
  intro v
  refine ⟨e.symm v, ?_⟩
  change e (Submodule.projectionOnto _ _ (isCompl_centralSpace s χ hχ hgr i)
    ((e.symm v : centralSpace A χ i) : A)) = v
  rw [Submodule.projectionOnto_apply_left]
  exact e.apply_symm_apply v

variable {W : Type uW} [AddCommGroup W] [Module k W] {ρ : Representation k G W}

include hχ hgr in
theorem range_inf_centralSpace_eq_bot_of_comp_eq_zero (f : ρ.IntertwiningMap A.ρ)
    (i : Fin n) (h : (centralGradedProjection s χ hχ hgr i).comp f = 0) :
    f.range ⊓ centralCharacterSpace A.ρ (χ i) 1 = ⊥ := by
  apply bot_unique
  rintro v ⟨⟨w, rfl⟩, hv⟩
  change f w ∈ centralSpace A χ i at hv
  let e := Classical.choice ((splitting_of_distinct_centralCharacters s χ hχ hgr).1 i)
  have hw : e (⟨f w, hv⟩ : centralSpace A χ i) = 0 := by
    have he := congrArg (fun q : ρ.IntertwiningMap (s.gradedRepresentation i).ρ => q w) h
    change e (Submodule.projectionOnto _ _ (isCompl_centralSpace s χ hχ hgr i) (f w)) = 0 at he
    rwa [Submodule.projectionOnto_apply_of_mem_left _ hv] at he
  have hz : (⟨f w, hv⟩ : centralSpace A χ i) = 0 := e.injective (by
    change e ⟨f w, hv⟩ = e 0
    rw [map_zero]
    exact hw)
  exact mem_bot_iff.mpr (congrArg Subtype.val hz)

include hχ hgr in
/-- The image of an intertwiner lies in the sum of those central character
spaces whose projections can be nonzero on the image. -/
theorem range_le_iSup_of_centralGradedProjection_eq_zero (f : ρ.IntertwiningMap A.ρ)
    (Allowed : Fin n → Prop)
    (h : ∀ i, ¬ Allowed i → (centralGradedProjection s χ hχ hgr i).comp f = 0) :
    f.range ≤ ⨆ i, ⨆ (_ : Allowed i), centralCharacterSpace A.ρ (χ i) 1 := by
  classical
  conv_lhs => rw [(splitting_of_distinct_centralCharacters s χ hχ hgr).2.2 f.range]
  refine iSup_le fun i => ?_
  by_cases hi : Allowed i
  · exact inf_le_right.trans (le_iSup_of_le i
      (le_iSup (fun _ : Allowed i => centralCharacterSpace A.ρ (χ i) 1) hi))
  · rw [range_inf_centralSpace_eq_bot_of_comp_eq_zero s χ hχ hgr f i (h i hi)]
    exact bot_le

include hχ hgr in
/-- A polynomial that vanishes on the permitted central scalars annihilates
any embedded representation whose other graded projections vanish. -/
theorem aeval_eq_zero_of_centralGradedProjection_eq_zero (f : ρ.IntertwiningMap A.ρ)
    (hf : Function.Injective f) (Allowed : Fin n → Prop)
    (h : ∀ i, ¬ Allowed i → (centralGradedProjection s χ hχ hgr i).comp f = 0)
    (z : Subgroup.center G) (p : k[X]) (hp : ∀ i, Allowed i → p.IsRoot (χ i z : k)) :
    aeval (ρ (z : G)) p = 0 := by
  have hspan : (⨆ i, ⨆ (_ : Allowed i), centralSpace A χ i) ≤
      LinearMap.ker (aeval (A.ρ (z : G)) p) := by
    refine iSup_le fun i => iSup_le fun hi v hv => ?_
    rw [LinearMap.mem_ker, Module.End.aeval_apply_of_mem_apply_eq_smul
      ((mem_centralCharacterSpace_one A.ρ (χ i) v).mp hv z), hp i hi, zero_smul]
  ext w
  apply hf
  rw [LinearMap.zero_apply, map_zero, intertwining_aeval]
  apply hspan
  have hw := range_le_iSup_of_centralGradedProjection_eq_zero s χ hχ hgr f Allowed h
    (show f w ∈ f.range from ⟨w, rfl⟩)
  change f w ∈ (⨆ i, ⨆ (_ : Allowed i), centralCharacterSpace A.ρ (χ i) 1).toSubmodule at hw
  simpa only [Langlands.Subrepresentation.toSubmodule_iSup] using hw

include hχ hgr in
/-- A nonzero embedded representation contains a central eigenvector with
one of the permitted characters. -/
theorem exists_central_eigenvector_of_centralGradedProjection_eq_zero [Nontrivial W]
    (f : ρ.IntertwiningMap A.ρ) (hf : Function.Injective f) (Allowed : Fin n → Prop)
    (h : ∀ i, ¬ Allowed i → (centralGradedProjection s χ hχ hgr i).comp f = 0) :
    ∃ (i : Fin n), Allowed i ∧ ∃ w : W, w ≠ 0 ∧
      ∀ z : Subgroup.center G, ρ (z : G) w = (χ i z : k) • w := by
  classical
  by_contra hnone
  have hzero (i : Fin n) : f.range ⊓ centralCharacterSpace A.ρ (χ i) 1 = ⊥ := by
    by_cases hi : Allowed i
    · apply bot_unique
      rintro v ⟨⟨w, rfl⟩, hv⟩
      have hw : ∀ z : Subgroup.center G, ρ (z : G) w = (χ i z : k) • w := by
        intro z
        apply hf
        rw [f.isIntertwining, map_smul]
        exact (mem_centralCharacterSpace_one A.ρ (χ i) (f w)).mp hv z
      have hzero : w = 0 := by
        by_contra hne
        exact hnone ⟨i, hi, w, hne, hw⟩
      exact mem_bot_iff.mpr (by rw [hzero, map_zero])
    · exact range_inf_centralSpace_eq_bot_of_comp_eq_zero s χ hχ hgr f i (h i hi)
  have heq : f.range = ⊥ := by
    rw [(splitting_of_distinct_centralCharacters s χ hχ hgr).2.2 f.range, funext hzero, iSup_bot]
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hm : f w ∈ f.range := ⟨w, rfl⟩
  rw [heq, mem_bot_iff] at hm
  exact hw (hf (hm.trans (map_zero f).symm))

end Langlands.CentralCharacterSplitting
