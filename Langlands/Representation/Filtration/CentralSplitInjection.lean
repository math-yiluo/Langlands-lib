import Langlands.Representation.Filtration.CentralCharacterSupport
import Langlands.Representation.Filtration.ActualGradedExtraction
import Langlands.Representation.Derivative.LevelCalculus

/-! # Injective intertwiners into a module split by distinct central characters -/

noncomputable section

namespace Langlands.CentralCharacterSplitting

universe uK uG uV uW uU

section Injective

variable {k : Type uK} [Field k] [Infinite k] {G : Type uG} [Group G]
  {A : Rep.{uV} k G} {n : ℕ} (s : ObjectRepFiltration A n)
  (χ : Fin n → Subgroup.center G →* kˣ) (hχ : Function.Injective χ)
  (hgr : ∀ (i : Fin n) (z : Subgroup.center G) (v : s.gradedRepresentation i),
    (s.gradedRepresentation i).ρ (z : G) v = (χ i z : k) • v)

variable {U : Type uU} [AddCommGroup U] [Module k U] {ρ : Representation k G U}
  {W : Type uW} [AddCommGroup W] [Module k W] {π : Representation k G W}

omit [Infinite k] in
/-- An injective intertwiner reflects membership in a central character space. -/
theorem mem_centralCharacterSpace_of_injective (ι : ρ.IntertwiningMap A.ρ)
    (hι : Function.Injective ι) {ψ : Subgroup.center G →* kˣ} {u : U}
    (hu : ι u ∈ centralCharacterSpace A.ρ ψ 1) : u ∈ centralCharacterSpace ρ ψ 1 := by
  rw [mem_centralCharacterSpace_one] at hu ⊢
  intro z
  apply hι
  rw [Representation.IntertwiningMap.isIntertwining, hu z, map_smul]

include hχ hgr in
/-- Let `ι` be an injective intertwiner into a representation split by distinct central
characters `χ i`. A nonzero intertwiner from the source of `ι` to a representation with
central character `χ i` forces the `i`-th central graded projection to be nonzero on the
image of `ι`. -/
theorem centralGradedProjection_comp_ne_zero_of_injective (ι : ρ.IntertwiningMap A.ρ)
    (hι : Function.Injective ι) (i : Fin n)
    (hπ : ∀ (z : Subgroup.center G) (w : W), π (z : G) w = (χ i z : k) • w)
    (f : ρ.IntertwiningMap π) (hf : f ≠ 0) :
    (centralGradedProjection s χ hχ hgr i).comp ι ≠ 0 := by
  intro hzero
  apply hf
  have hbot := range_inf_centralSpace_eq_bot_of_comp_eq_zero s χ hχ hgr ι i hzero
  have hsplit := (splitting_of_distinct_centralCharacters s χ hχ hgr).2.2 ι.range
  let P : Fin n → Submodule k A := fun j =>
    (ι.range ⊓ centralCharacterSpace A.ρ (χ j) 1).toSubmodule
  have hrange : ∀ x ∈ ⨆ j, P j, x ∈ ι.range.toSubmodule := by
    intro x hx
    have hle : (⨆ j, P j) ≤ ι.range.toSubmodule :=
      iSup_le fun j => fun y hy => (Submodule.mem_inf.mp hy).1
    exact hle hx
  have key : ∀ x ∈ ⨆ j, P j, ∀ u : U, ι u = x → f u = 0 := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem j y hy =>
        intro u hu
        by_cases hji : j = i
        · subst hji
          have hy' : y ∈ (ι.range ⊓ centralCharacterSpace A.ρ (χ j) 1).toSubmodule := hy
          rw [hbot] at hy'
          have hy0 : y = 0 := hy'
          have hu0 : u = 0 := hι (by rw [hu, hy0, map_zero])
          rw [hu0, map_zero]
        · have hyC : y ∈ centralCharacterSpace A.ρ (χ j) 1 := (Submodule.mem_inf.mp hy).2
          rw [← hu] at hyC
          exact intertwiningMap_apply_eq_zero hπ f (fun h => hji (hχ h))
            (mem_centralCharacterSpace_of_injective ι hι hyC)
    | zero =>
        intro u hu
        have hu0 : u = 0 := hι (by rw [hu, map_zero])
        rw [hu0, map_zero]
    | add x y hx hy ihx ihy =>
        intro u hu
        obtain ⟨a, ha⟩ := (Representation.IntertwiningMap.mem_range _ _ ι x).mp (hrange x hx)
        obtain ⟨b, hb⟩ := (Representation.IntertwiningMap.mem_range _ _ ι y).mp (hrange y hy)
        have hab : u = a + b := hι (by rw [hu, map_add, ha, hb])
        rw [hab, map_add, ihx a ha, ihy b hb, add_zero]
  ext u
  have hmem : ι u ∈ ⨆ j, P j := by
    have h := congrArg Subrepresentation.toSubmodule hsplit
    rw [Langlands.Subrepresentation.toSubmodule_iSup] at h
    show ι u ∈ ⨆ j, (ι.range ⊓ centralCharacterSpace A.ρ (χ j) 1).toSubmodule
    rw [← h]
    exact (Representation.IntertwiningMap.mem_range _ _ ι _).mpr ⟨u, rfl⟩
  exact key _ hmem u rfl

end Injective

section Exact

open CategoryTheory

variable {G : Type uG} [Group G] [TopologicalSpace G] {H : Type uW} [Group H] [TopologicalSpace H]
  {J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uW, uV} ℂ H}
  (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
  {P : SmoothRep.{0, uG, uV} ℂ G} {n : ℕ} (s : ObjectRepFiltration (J.obj P).obj n)
  (χ : Fin n → Subgroup.center H →* ℂˣ) (hχ : Function.Injective χ)
  (hgr : ∀ (i : Fin n) (z : Subgroup.center H) (v : s.gradedRepresentation i),
    (s.gradedRepresentation i).ρ (z : H) v = (χ i z : ℂ) • v)

include hJ hχ hgr in
/-- Let `Z ⊆ Y ⊆ P` be invariant subspaces given by injective morphisms and let `J` be an exact
functor whose value at `P` is split by distinct central characters. If `J Z` has a nonzero
morphism to a representation with central character `χ i`, then `J Y` has a nonzero morphism to
the `i`-th graded piece. -/
theorem exists_smoothGradedObject_hom_of_injective_comp {Y Z : SmoothRep.{0, uG, uV} ℂ G}
    (ι : Y ⟶ P) (hι : Function.Injective (SmoothRep.hom ι)) (κ : Z ⟶ Y)
    (hκ : Function.Injective (SmoothRep.hom κ)) (i : Fin n) {T : SmoothRep.{0, uW, uV} ℂ H}
    (hT : ∀ (z : Subgroup.center H) (w : T), T.representation (z : H) w = (χ i z : ℂ) • w)
    (f : J.obj Z ⟶ T) (hf : f ≠ 0) :
    ∃ g : J.obj Y ⟶ s.smoothGradedObject i, g ≠ 0 := by
  have hinj : Function.Injective (SmoothRep.hom (J.map (κ ≫ ι))) :=
    Derivative.LevelCalculus.map_injective_of_exact hJ (κ ≫ ι) (hι.comp hκ)
  have hf' : SmoothRep.hom f ≠ 0 := by
    intro h0
    apply hf
    rw [← SmoothRep.ofHom_hom f, h0]
    rfl
  have hne := centralGradedProjection_comp_ne_zero_of_injective s χ hχ hgr
    (SmoothRep.hom (J.map (κ ≫ ι))) hinj i hT (SmoothRep.hom f) hf'
  refine ⟨SmoothRep.ofHom ((centralGradedProjection s χ hχ hgr i).comp
    (SmoothRep.hom (J.map ι))), ?_⟩
  intro h0
  apply hne
  have h1 : (centralGradedProjection s χ hχ hgr i).comp (SmoothRep.hom (J.map ι)) = 0 := by
    have := congrArg SmoothRep.hom h0
    exact this
  rw [J.map_comp, SmoothRep.hom_comp]
  change ((centralGradedProjection s χ hχ hgr i).comp (SmoothRep.hom (J.map ι))).comp
    (SmoothRep.hom (J.map κ)) = 0
  rw [h1]
  rfl

include hJ hχ hgr in
/-- For a short exact sequence `Y → P → Q` and an exact functor `J` whose value at `P` is split
by distinct central characters, a nonzero graded piece of `J P` receives a nonzero morphism from
`J Y` or from `J Q`. -/
theorem exists_smoothGradedObject_hom_of_isShortExact {Y Q : SmoothRep.{0, uG, uV} ℂ G}
    {ι : Y ⟶ P} {q : P ⟶ Q} (hex : Derivative.LevelCalculus.IsShortExact ι q) (i : Fin n)
    [Nontrivial (s.smoothGradedObject i)] :
    (∃ g : J.obj Y ⟶ s.smoothGradedObject i, g ≠ 0) ∨
      ∃ g : J.obj Q ⟶ s.smoothGradedObject i, g ≠ 0 := by
  classical
  let p := centralGradedProjection s χ hχ hgr i
  by_cases h0 : p.comp (SmoothRep.hom (J.map ι)) = 0
  · right
    have hex' := Derivative.LevelCalculus.isShortExact_map hJ hex
    let q' := (SmoothRep.hom (J.map q)).toLinearMap
    have hker : LinearMap.ker q' ≤ LinearMap.ker p.toLinearMap := by
      intro x hx
      rw [← hex'.exact] at hx
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun F => (F : Representation.IntertwiningMap _ _) y) h0
    let e := q'.quotKerEquivOfSurjective hex'.surjective
    let gl := ((LinearMap.ker q').liftQ p.toLinearMap hker).comp e.symm.toLinearMap
    have hgl : ∀ x, gl (q' x) = p x := by
      intro x
      change (LinearMap.ker q').liftQ p.toLinearMap hker (e.symm (q' x)) = p x
      have : e.symm (q' x) = (LinearMap.ker q').mkQ x := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [this]
      rfl
    let g : (J.obj Q).representation.IntertwiningMap (s.smoothGradedObject i).representation :=
      { toLinearMap := gl
        isIntertwining' := by
          intro h
          ext w
          obtain ⟨x, rfl⟩ := hex'.surjective w
          change gl ((J.obj Q).representation h (q' x)) =
            (s.smoothGradedObject i).representation h (gl (q' x))
          have hq : (J.obj Q).representation h (q' x) =
              q' ((J.obj P).representation h x) :=
            (Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom (J.map q)) h x).symm
          rw [hq, hgl, hgl]
          exact Representation.IntertwiningMap.isIntertwining _ _ p h x }
    refine ⟨SmoothRep.ofHom g, ?_⟩
    intro hg
    obtain ⟨v, hv⟩ := exists_ne (0 : s.smoothGradedObject i)
    obtain ⟨x, hx⟩ := centralGradedProjection_surjective s χ hχ hgr i v
    apply hv
    have h1 : SmoothRep.hom (SmoothRep.ofHom g) (q' x) = 0 := by
      rw [hg]
      rfl
    rw [← hx]
    exact (hgl x).symm.trans h1
  · left
    refine ⟨SmoothRep.ofHom (p.comp (SmoothRep.hom (J.map ι))), ?_⟩
    intro hg
    exact h0 (congrArg SmoothRep.hom hg)

end Exact

end Langlands.CentralCharacterSplitting
