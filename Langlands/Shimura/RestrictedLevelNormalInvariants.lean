import Langlands.Shimura.RestrictedLevelGaloisColimit
import Langlands.Shimura.ProPLevels
import Langlands.Shimura.RestrictedLevelReindex
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures

/-! # The fixed-vector comparison from invariants under normal sublevels

For a level-trivial presheaf of modules `F` on compact open levels satisfying a downward closed,
conjugation stable property `P`, the inclusion `F(U) → colim_K F(K)` is injective with image the
`U`-fixed vectors as soon as, for all levels `V ≤ U` satisfying `P` with `V` normal in `U`, the
restriction `F(U) → F(V)` is injective with image the classes fixed by the arrows `V ⟶ V` with
element in `U`. See `RestrictedLevelNormalInvariants.md`.
-/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Shimura.RestrictedLevelColimit

open CategoryTheory CategoryTheory.Limits Opposite CompactOpenLevel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ObjectProperty (CompactOpenLevel G)} [IsDownwardClosed P] [Nonempty P.FullSubcategory]
  {R : Type u} [CommRing R] [HasColimitsOfShape (RestrictedOrdered P)ᵒᵖ (ModuleCat.{u} R)]
  (F : P.FullSubcategoryᵒᵖ ⥤ ModuleCat.{u} R)

/-- A class from level `U` that vanishes in the colimit already vanishes at some smaller level
satisfying `P`. -/
theorem exists_map_restrictedHom_eq_zero (U : P.FullSubcategory) (x : F.obj (op U))
    (hx : (ι F U).hom x = 0) :
    ∃ (V : P.FullSubcategory) (hVU : V.obj.subgroup ≤ U.obj.subgroup),
      (F.map (restrictedHom P hVU).op).hom x = 0 := by
  obtain ⟨j, i, hj⟩ := Concrete.colimit_rep_eq_zero.{u, u} R (diagram F)
    (op ⟨U.obj, U.property⟩) x hx
  exact ⟨⟨j.unop.val, j.unop.property⟩, leOfHom i.unop, hj⟩

omit [Nonempty P.FullSubcategory] in
/-- The normal core in `U` of a level `K`, as a level satisfying `P`: it lies in `U` and in
`K`, and is normal in `U`. -/
abbrev normalCoreLevel (U K : P.FullSubcategory) : P.FullSubcategory :=
  ⟨U.obj.normalCoreIn K.obj.subgroup K.obj.openSubgroup.isOpen,
    IsDownwardClosed.of_le (U.obj.normalCoreIn_le_self K.obj.openSubgroup.isOpen) U.property⟩

omit [Nonempty P.FullSubcategory] in
theorem normalCoreLevel_le_left (U K : P.FullSubcategory) :
    (normalCoreLevel U K).obj.subgroup ≤ U.obj.subgroup :=
  U.obj.normalCoreIn_le_self K.obj.openSubgroup.isOpen

omit [Nonempty P.FullSubcategory] in
theorem normalCoreLevel_le_right (U K : P.FullSubcategory) :
    (normalCoreLevel U K).obj.subgroup ≤ K.obj.subgroup :=
  U.obj.normalCoreIn_le K.obj.openSubgroup.isOpen

omit [Nonempty P.FullSubcategory] in
instance normalCoreLevel_normal (U K : P.FullSubcategory) :
    ((normalCoreLevel U K).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  U.obj.normalCoreIn_normal K.obj.openSubgroup.isOpen

/-- If restriction to normal sublevels satisfying `P` is injective, every level injects into
the colimit. -/
theorem injective_ι_of_normal
    (hinj : ∀ (U V : P.FullSubcategory) (hVU : V.obj.subgroup ≤ U.obj.subgroup),
      (V.obj.subgroup.subgroupOf U.obj.subgroup).Normal →
        Function.Injective (F.map (restrictedHom P hVU).op).hom)
    (U : P.FullSubcategory) : Function.Injective (ι F U).hom := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨K, hKU, hK⟩ := exists_map_restrictedHom_eq_zero F U x hx
  refine hinj U (normalCoreLevel U K) (normalCoreLevel_le_left U K) inferInstance ?_
  rw [map_zero, ← CompactOpenLevel.restrictedHom_comp (normalCoreLevel_le_right U K) hKU, op_comp, F.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, hK, map_zero]

variable [IsConjStable P]

/-- If restriction to normal sublevels `V ≤ U` satisfying `P` is injective with image containing
the classes fixed by the arrows `V ⟶ V` with element in `U`, the fixed-vector comparison holds at
every level satisfying `P`. -/
theorem fixedVectorComparison_of_normal (hF : IsLevelTrivial F)
    (hinj : ∀ (U V : P.FullSubcategory) (hVU : V.obj.subgroup ≤ U.obj.subgroup),
      (V.obj.subgroup.subgroupOf U.obj.subgroup).Normal →
        Function.Injective (F.map (restrictedHom P hVU).op).hom)
    (hinv : ∀ (U V : P.FullSubcategory) (hVU : V.obj.subgroup ≤ U.obj.subgroup),
      (V.obj.subgroup.subgroupOf U.obj.subgroup).Normal →
        ∀ y : F.obj (op V), (∀ a : V ⟶ V, a.hom.element ∈ U.obj.subgroup →
          (F.map a.op).hom y = y) → y ∈ Set.range (F.map (restrictedHom P hVU).op).hom)
    (U : P.FullSubcategory) : FixedVectorComparison F U := by
  refine ⟨injective_ι_of_normal F hinj U, Set.ext fun z => ⟨?_, fun hz => ?_⟩⟩
  · rintro ⟨x, rfl⟩ u hu
    exact translate_ι_apply_of_mem F hF hu x
  · obtain ⟨K, y, rfl⟩ := exists_ι_apply F z
    let V := normalCoreLevel U K
    have hVK : V.obj.subgroup ≤ K.obj.subgroup := normalCoreLevel_le_right U K
    have hVU : V.obj.subgroup ≤ U.obj.subgroup := normalCoreLevel_le_left U K
    have hy : (ι F V).hom ((F.map (restrictedHom P hVK).op).hom y) = (ι F K).hom y := by
      rw [← map_restrictedHom_ι F hVK]
      rfl
    have hfix : ∀ a : V ⟶ V, a.hom.element ∈ U.obj.subgroup →
        (F.map a.op).hom ((F.map (restrictedHom P hVK).op).hom y) =
          (F.map (restrictedHom P hVK).op).hom y := by
      intro a ha
      apply injective_ι_of_normal F hinj V
      have e := congrArg (fun f => f.hom ((F.map (restrictedHom P hVK).op).hom y)) (map_ι F a)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
      rw [e, hy]
      exact hz _ ha
    obtain ⟨x, hx⟩ := hinv U V hVU inferInstance _ hfix
    refine ⟨x, ?_⟩
    rw [← map_restrictedHom_ι F hVU, ModuleCat.hom_comp, LinearMap.comp_apply, hx, hy]

end Langlands.Shimura.RestrictedLevelColimit
