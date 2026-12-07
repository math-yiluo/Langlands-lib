import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules
import Langlands.AlgebraicGeometry.Modules.ClosedImmersionHigherDirectImageVanishingProof
import Mathlib.Topology.Sheaves.LocallySurjective

/-! # Kernels and cokernels of finite locally free sheaves of modules on a space -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

variable {X : TopCat.{0}} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}

/-- Restrict a finite free trivialization on `V` to a smaller open `W`. -/
def restrictFreeIso {M : SheafOfModules.{0} S} {V W : Opens X} (h : W ≤ V) {d : ℕ}
    (b : free (Fin d) ≅ M.over V) : free (Fin d) ≅ M.over W :=
  mapFreeIso (overMap S (homOfLE h)) (Fin d) (overMapUnitIso (R := S) (homOfLE h)).symm ≪≫
    (overMap S (homOfLE h)).mapIso b ≪≫ (overFunctorMap S (homOfLE h)).app M

/-- The basis sections of a restricted trivialization are restrictions of the original ones. -/
theorem restrictFreeIso_freeHomEquiv_val {M : SheafOfModules.{0} S} {V W : Opens X} (h : W ≤ V)
    {d : ℕ} (b : free (Fin d) ≅ M.over V) (j : Fin d) (W' : (Over W)ᵒᵖ) :
    ((M.over W).freeHomEquiv (restrictFreeIso h b).hom j).val W' =
      ((M.over V).freeHomEquiv b.hom j).val (op ((Over.map (homOfLE h)).obj W'.unop)) := by
  have hj : ιFree j ≫ (restrictFreeIso h b).hom =
      (overMapUnitIso (R := S) (homOfLE h)).inv ≫ (overMap S (homOfLE h)).map (ιFree j ≫ b.hom) ≫
        (overFunctorMap S (homOfLE h)).hom.app M := by
    simp only [restrictFreeIso, Iso.trans_hom, ιFree_mapFreeIso_hom_assoc, Iso.symm_hom,
      Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  change ((M.over W).unitHomEquiv (ιFree j ≫ (restrictFreeIso h b).hom)).val W' = _
  rw [hj]
  rfl

/-- An epimorphism of sheaves of modules on a space is locally surjective on sections. -/
theorem exists_local_preimage {N M : SheafOfModules.{0} S} (p : N ⟶ M) [Epi p] {V : Opens X}
    (t : M.val.obj (op V)) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧ ∃ u : N.val.obj (op W),
      p.val.app (op W) u = M.val.map (homOfLE h).op t := by
  have hp : TopCat.Presheaf.IsLocallySurjective ((toSheaf S).map p).hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi ((toSheaf S).map p)).2
      (@preserves_epi_of_preservesColimit _ _ _ _ _ _ _ p
        (Langlands.AlgebraicGeometry.Modules.ClosedImmersionHigherDirectImageVanishing.toSheaf_preservesColimit
          S (span p p)) _)
  obtain ⟨W, hWV, ⟨u, hu⟩, hxW⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 hp V t x hx
  exact ⟨W, hWV, hxW, u, hu⟩

/-- Finitely many sections of the target of an epimorphism lift on a common neighbourhood. -/
theorem exists_local_preimages {N M : SheafOfModules.{0} S} (p : N ⟶ M) [Epi p] {V : Opens X}
    {m : ℕ} (t : Fin m → M.val.obj (op V)) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧ ∃ u : Fin m → N.val.obj (op W),
      ∀ j, p.val.app (op W) (u j) = M.val.map (homOfLE h).op (t j) := by
  choose W hW hxW u hu using fun j ↦ exists_local_preimage p (t j) hx
  have hle (j : Fin m) : V ⊓ ⨅ k, W k ≤ W j := inf_le_right.trans (iInf_le _ j)
  refine ⟨V ⊓ ⨅ j, W j, inf_le_left, ?_, fun j ↦ N.val.map (homOfLE (hle j)).op (u j),
    fun j ↦ ?_⟩
  · refine ⟨hx, ?_⟩
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.2 hxW
  · rw [PresheafOfModules.naturality_apply, hu j, ← PresheafOfModules.map_comp_apply]
    rfl

/-- The section of the restriction `N.over W` determined by an element of `N` over `W`. -/
def overSectionOfElement {N : SheafOfModules.{0} S} {W : Opens X} (u : N.val.obj (op W)) :
    (N.over W).sections :=
  PresheafOfModules.sectionsMk (fun W' ↦ N.val.map W'.unop.hom.op u) <| by
    intro W' W'' i
    change N.val.map i.unop.left.op (N.val.map W'.unop.hom.op u) = N.val.map W''.unop.hom.op u
    rw [← PresheafOfModules.map_comp_apply]
    rfl

/-- Near every point, an epimorphism onto a module trivialized on `V` has a section. -/
theorem exists_local_section {N M : SheafOfModules.{0} S} (p : N ⟶ M) [Epi p] {V : Opens X}
    {m : ℕ} (b : free (Fin m) ≅ M.over V) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (_ : W ≤ V), x ∈ W ∧ ∃ s : M.over W ⟶ N.over W, s ≫ p.over W = 𝟙 _ := by
  let sec := (M.over V).freeHomEquiv b.hom
  obtain ⟨W, h, hxW, u, hu⟩ :=
    exists_local_preimages p (fun j ↦ (sec j).val (op (Over.mk (𝟙 V)))) hx
  let σ : free (Fin m) ⟶ N.over W :=
    (N.over W).freeHomEquiv.symm fun j ↦ overSectionOfElement (u j)
  refine ⟨W, h, hxW, (restrictFreeIso h b).inv ≫ σ, ?_⟩
  suffices hσ : σ ≫ p.over W = (restrictFreeIso h b).hom by
    rw [Category.assoc, hσ, Iso.inv_hom_id]
  apply (M.over W).freeHomEquiv.injective
  funext j
  rw [freeHomEquiv_comp_apply, Equiv.apply_symm_apply]
  ext W'
  rw [restrictFreeIso_freeHomEquiv_val]
  change p.val.app (op W'.unop.left) (N.val.map W'.unop.hom.op (u j)) = _
  rw [PresheafOfModules.naturality_apply, hu j]
  exact (M.val.map_comp_apply _ _ _).symm.trans <| (sec j).property (Over.homMk (V := Over.mk (𝟙 V))
    (U := (Over.map (homOfLE h)).obj W'.unop) (homOfLE (W'.unop.hom.le.trans h))).op

/-- A morphism with a section in an abelian category splits its source as the biproduct
of its kernel and its target. -/
def isoKernelBiprodOfSection {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {A B : 𝒜} (q : A ⟶ B)
    (s : B ⟶ A) (hs : s ≫ q = 𝟙 B) : A ≅ kernel q ⊞ B where
  hom := biprod.lift (kernel.lift q (𝟙 A - q ≫ s) (by simp [hs])) q
  inv := biprod.desc (kernel.ι q) s
  hom_inv_id := by simp
  inv_hom_id := by ext <;> simp [hs, reassoc_of% hs]

/-- Restriction to an open preserves limits, which are computed on sections. -/
lemma overFunctor_preservesLimit {K : Type} [SmallCategory K] (F : K ⥤ SheafOfModules.{0} S)
    (W : Opens X) : PreservesLimit F (overFunctor S W) :=
  preservesLimit_of_preserves_limit_cone (limit.isLimit F) <|
    isLimitOfReflects (SheafOfModules.forget _) <|
      PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun Y ↦
        isLimitOfPreserves (SheafOfModules.evaluation S (op Y.unop.left)) (limit.isLimit F)

instance overFunctor_preservesFiniteLimits (W : Opens X) :
    PreservesFiniteLimits (overFunctor.{0} S W) where
  preservesFiniteLimits _ _ _ := ⟨fun {F} ↦ overFunctor_preservesLimit F W⟩

instance overFunctor_additive (W : Opens X) : (overFunctor.{0} S W).Additive where
  map_add := rfl

instance overFunctor_preservesBinaryBiproducts (W : Opens X) :
    PreservesBinaryBiproducts (overFunctor.{0} S W) :=
  preservesBinaryBiproducts_of_preservesBinaryProducts _

/-- Restriction to an open commutes with kernels and binary biproducts. -/
def overKernelBiprodIso {N M : SheafOfModules.{0} S} (p : N ⟶ M) (W : Opens X) :
    (kernel p ⊞ M).over W ≅ kernel (p.over W) ⊞ M.over W :=
  (overFunctor.{0} S W).mapBiprod (kernel p) M ≪≫
    biprod.mapIso (PreservesKernel.iso (overFunctor.{0} S W) p) (Iso.refl _)

/-- Near every point, the source of an epimorphism between finite locally free modules is
the restriction of the biproduct of its kernel and its target. -/
theorem IsFiniteLocallyFreeModule.kernel_biprod {N M : SheafOfModules.{0} S} (p : N ⟶ M)
    [Epi p] (hN : IsFiniteLocallyFreeModule N) (hM : IsFiniteLocallyFreeModule M) :
    IsFiniteLocallyFreeModule (kernel p ⊞ M) := by
  intro x
  obtain ⟨U, hxU, n, ⟨bN⟩⟩ := hN x
  obtain ⟨V, hxV, m, ⟨bM⟩⟩ := hM x
  obtain ⟨W, hW, hxW, s, hs⟩ :=
    exists_local_section p (restrictFreeIso (inf_le_left : V ⊓ U ≤ V) bM) (x := x) ⟨hxV, hxU⟩
  exact ⟨W, hxW, n, ⟨restrictFreeIso (hW.trans inf_le_right) bN ≪≫
    isoKernelBiprodOfSection (p.over W) s hs ≪≫ (overKernelBiprodIso p W).symm⟩⟩

instance overFunctor_preservesColimits (W : Opens X) :
    PreservesColimitsOfSize.{0, 0} (overFunctor.{0} S W) := by
  have : (overFunctor.{0} S W).IsLeftAdjoint := by unfold overFunctor; infer_instance
  exact (Adjunction.ofIsLeftAdjoint _).leftAdjoint_preservesColimits

/-- On an open where both modules are trivialized, the cokernel of a morphism between finite
free modules has a finite presentation. -/
theorem exists_finite_presentation_over_cokernel {E' E : SheafOfModules.{0} S} (φ : E' ⟶ E)
    {W : Opens X} {a c : ℕ} (b' : free (Fin a) ≅ E'.over W) (b : free (Fin c) ≅ E.over W) :
    ∃ P : ((cokernel φ).over W).Presentation, P.IsFinite := by
  let G := overFunctor.{0} S W
  let f : free (Fin a) ⟶ free (Fin c) := b'.hom ≫ G.map φ ≫ b.inv
  have hc := isColimitOfHasCokernelOfPreservesColimit G φ
  have H' := CokernelCofork.isColimitOfIsColimitOfIff hc f b fun _ ψ ↦ by
    simp only [f, Category.assoc, Iso.inv_hom_id_assoc]
    exact ⟨fun h ↦ by rw [h, comp_zero], fun h ↦ by rwa [← cancel_epi b'.hom, comp_zero]⟩
  exact ⟨presentationOfIsCokernelFree f _ _ H',
    { isFiniteType_generators := ⟨show Finite (Fin c) from inferInstance⟩
      isFiniteType_relations := ⟨show Finite (Fin a) from inferInstance⟩ }⟩

/-- The cokernel of a morphism between finite locally free modules is of finite
presentation. -/
theorem IsFiniteLocallyFreeModule.isFinitePresentation_cokernel {E' E : SheafOfModules.{0} S}
    (φ : E' ⟶ E) (hE' : IsFiniteLocallyFreeModule E') (hE : IsFiniteLocallyFreeModule E) :
    SheafOfModules.IsFinitePresentation.{0} (cokernel φ) := by
  have key (x : X) : ∃ (U : Opens X) (_ : x ∈ U) (P : ((cokernel φ).over U).Presentation),
      P.IsFinite := by
    obtain ⟨U, hxU, a, ⟨b'⟩⟩ := hE' x
    obtain ⟨V, hxV, c, ⟨b⟩⟩ := hE x
    exact ⟨U ⊓ V, ⟨hxU, hxV⟩, exists_finite_presentation_over_cokernel φ
      (restrictFreeIso inf_le_left b') (restrictFreeIso inf_le_right b)⟩
  choose U hx P hP using key
  let q : (cokernel φ).QuasicoherentData :=
    { I := X
      X := U
      coversTop := (Opens.coversTop_iff (X : Type) U).mpr <| by
        apply top_unique
        intro x _
        exact Opens.mem_iSup.mpr ⟨x, hx x⟩
      presentation := P }
  exact ⟨q, ⟨hP⟩⟩

end Langlands.Cohomology.ArtinComparison
