import Langlands.AlgebraicGeometry.NormalizationQuotient.Support
import Langlands.AlgebraicGeometry.Modules.ModuleSupport
import Langlands.AlgebraicGeometry.Modules.RelativeFlatness
import Langlands.Cohomology.FiniteClosedSupportSheafProof
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FiniteType
import StacksFrontier.RingTheory.Support.Finite

/-! # Germs of the normalization quotient under a finite map -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.Defect
open Modules Langlands.Cohomology.FiniteClosedSupportSheaf

variable {S Y Z : Scheme.{u}}

/-- A finite family of distinct closed points covering the support gives a
product decomposition by the actual germ maps, including any zero stalks. -/
theorem germPi_bijective (M : S.Modules) {ι : Type v} [Finite ι] (x : ι → S)
    (hi : Function.Injective x) (hc : ∀ i, IsClosed ({x i} : Set S))
    (hs : stalkSupport M ⊆ Set.range x) :
    Function.Bijective (fun s : Γ(M, ⊤) => fun i => M.presheaf.germ ⊤ (x i) trivial s) := by
  classical
  let F : TopCat.Sheaf AddCommGrpCat.{u} S := (SheafOfModules.toSheaf S.ringCatSheaf).obj M
  have hz : ∀ y, y ∉ Set.range x →
      IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).obj F.obj) := by
    intro y hy
    by_contra h
    exact hy (hs h)
  constructor
  · intro a b hab
    apply TopCat.Presheaf.section_ext F ⊤ a b
    intro y _
    by_cases hy : y ∈ Set.range x
    · obtain ⟨i, rfl⟩ := hy
      exact congrFun hab i
    · have : Subsingleton (F.presheaf.stalk y) := AddCommGrpCat.subsingleton_of_isZero (hz y hy)
      exact Subsingleton.elim _ _
  intro t
  have hclosed (T : Set S) : IsClosed (Set.range x ∩ T) :=
    isClosed_inter (Set.finite_range x) (by rintro _ ⟨i, rfl⟩; exact hc i) T
  let O (i : ι) : S.Opens := ⟨(Set.range x ∩ {x i}ᶜ)ᶜ, (hclosed _).isOpen_compl⟩
  have hx (i : ι) : x i ∈ O i := fun h => h.2 rfl
  choose V hV hv u hu using fun i => M.presheaf.exists_le_germ_eq (t i) (hx i)
  let C : S.Opens := ⟨(Set.range x)ᶜ, (by simpa using hclosed Set.univ :
    IsClosed (Set.range x)).isOpen_compl⟩
  let W : Option ι → S.Opens := fun i => Option.elim i C V
  have hcover : (⊤ : S.Opens) ≤ iSup W := by
    intro y _
    rw [Opens.mem_iSup]
    by_cases hy : y ∈ Set.range x
    · obtain ⟨i, rfl⟩ := hy
      exact ⟨some i, hv i⟩
    exact ⟨none, hy⟩
  have unique (i : Option ι) (j : ι) (h : x j ∈ W i) : i = some j := by
    cases i with
    | none => exact (h (Set.mem_range_self j)).elim
    | some i =>
      apply congrArg some
      exact hi (by by_contra hn; exact hV i h ⟨Set.mem_range_self j, Ne.symm hn⟩)
  let sf : ∀ i : Option ι, F.1.obj (op (W i)) := fun i =>
    match i with
    | none => 0
    | some j => u j
  have hcompat : TopCat.Presheaf.IsCompatible F.1 W sf := by
    intro i j
    by_cases hij : i = j
    · subst i; rfl
    have hdisj : ∀ y ∈ W i ⊓ W j, y ∉ Set.range x := by
      rintro _ ⟨hyi, hyj⟩ ⟨k, rfl⟩
      exact hij ((unique i k hyi).trans (unique j k hyj).symm)
    rw [eq_zero_of_forall_not_mem F hz hdisj (F.1.map _ (sf i)),
      eq_zero_of_forall_not_mem F hz hdisj (F.1.map _ (sf j))]
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top) hcover sf hcompat
  refine ⟨s, funext fun i => ?_⟩
  have hr : M.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op s = u i := hs (some i)
  exact (M.presheaf.germ_res_apply (homOfLE le_top) (x i) (hv i) s).symm.trans
    ((congrArg (M.presheaf.germ (V i) (x i) (hv i)) hr).trans (hu i))

section Image
variable (y : Y ⟶ S) [IsFinite y] (ξ : Z ⟶ Y)

theorem pushforward_quasicoherent (hξ : IsCurveNormalization ξ) :
    ((Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)).IsQuasicoherent := by
  have := hξ.1
  exact QuasicoherentLocal.isQuasicoherent_pushforward y _

theorem pushforward_finite_type (hξ : IsCurveNormalization ξ) :
    ((Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)).IsFiniteType := by
  have := hξ.1
  exact Stacks.AlgebraicGeometry.TopDegreeFiniteType.isFiniteType_pushforward_of_isFinite y _

/-- The direct image of the normalization quotient is supported on the
image of the complement of the open of agreement. -/
theorem pushforward_finite_support [IsNoetherian Y] (hd : topologicalKrullDim Y = 1)
    (hξ : IsCurveNormalization ξ) :
    HasFiniteClosedSupport ((Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)) := by
  obtain ⟨hf, _, U, hU, _, hi⟩ := hξ
  let T := (U : Set Y)ᶜ
  let M := normalizationQuotient ξ
  let E := (Scheme.Modules.pushforward y).obj M
  have hz (z : Y) (hz : z ∉ T) :
      IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat z).obj M.presheaf) := by
    by_contra h
    apply NormalizationQuotient.outside_support ξ U z (not_not.mp hz)
    rw [Scheme.IdealSheafData.range_subschemeι, NormalizationQuotient.supportIdeal,
      ← Scheme.Modules.supp_eq_support_schemeTheoreticSupport,
      SheafOfModules.mem_supp_iff_nontrivial_stalk]
    exact mem_stalkSupport_iff_nontrivial.mp (show z ∈ stalkSupport M from h)
  refine HasFiniteClosedSupport.of_subset ((SimultaneousNormalization.finite_compl hd U hU).image y)
    ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [← Set.image_singleton]
    exact y.isClosedMap _ (SimultaneousNormalization.closed_compl hd U hU z hz)
  intro x hx
  by_contra hxT
  let V : S.Opens := ⟨(y '' T)ᶜ, (y.isClosedMap T U.2.isClosed_compl).isOpen_compl⟩
  let F : TopCat.Sheaf AddCommGrpCat.{u} Y := (SheafOfModules.toSheaf Y.ringCatSheaf).obj M
  have vanishes (a : E.presheaf.stalk x) : a = 0 := by
    obtain ⟨W, hw, hxW, s, rfl⟩ := E.presheaf.exists_le_germ_eq a (show x ∈ V from hxT)
    have hs : s = 0 := eq_zero_of_forall_not_mem F hz (V := y ⁻¹ᵁ W)
      (fun z h hz => hw h ⟨z, hz, rfl⟩) s
    rw [hs, map_zero]
  have : Nontrivial (E.presheaf.stalk x) := mem_stalkSupport_iff_nontrivial.mp hx
  exact not_subsingleton (E.presheaf.stalk x) ⟨fun a b => (vanishes a).trans (vanishes b).symm⟩

end Image

open Stacks.ModuleStalkSpecialization

/-- A supporting prime of a stalk gives a point of the sheaf support. -/
private theorem mem_support_fromSpecStalk (M : S.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (x : S) (p : PrimeSpectrum (S.presheaf.stalk x))
    (hp : p ∈ Module.support (S.presheaf.stalk x) (Modules.stalk M x)) :
    S.fromSpecStalk x p ∈ stalkSupport M := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let := (S.presheaf.germ U x hx).hom.toAlgebra
  let := sectionsStalkModule M hx
  have := moduleFinite_sections_on_affine M U hU
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have := isLocalizedModule_germₗ M hU hx
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk x) (Modules.stalk M x) :=
    isScalarTower_sectionsStalk M hx
  let q := PrimeSpectrum.comap (S.presheaf.germ U x hx).hom p
  have hq : q ∈ Module.support Γ(S, U) Γ(M, U) := by
    have h := IsLocalizedModule.isBaseChange (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (S.presheaf.stalk x) (germₗ M hx)
    rw [h.support_eq_preimage_comap] at hp
    exact hp
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk, Scheme.Hom.comp_apply]
  change hU.fromSpec q ∈ stalkSupport M
  have hy : hU.fromSpec q ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact Set.mem_range_self q
  rw [mem_stalkSupport_iff_nontrivial]
  apply (SheafOfModules.mem_supp_iff_nontrivial_stalk M _).mp
  apply (Scheme.Modules.mem_support_sections_iff_mem_supp M ⟨U, hU⟩ _ hy).mp
  have he : hU.primeIdealOf ⟨hU.fromSpec q, hy⟩ = q :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
  exact he.symm ▸ hq

/-- The stalk of a finite type quasi-coherent module with finite closed
support on a locally Noetherian scheme has finite length. -/
theorem stalk_finiteLength [IsLocallyNoetherian S] (M : S.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (h : HasFiniteClosedSupport M) (x : S) :
    IsFiniteLength (S.presheaf.stalk x) (Modules.stalk M x) := by
  rcases subsingleton_or_nontrivial (Modules.stalk M x) with ht | ht
  · exact IsFiniteLength.of_subsingleton
  have : Module.Finite (S.presheaf.stalk x) (Modules.stalk M x) :=
    SheafOfModules.finite_stalk S.sheaf M x
  apply isFiniteLength_of_support
  have hs : Module.support (S.presheaf.stalk x) (Modules.stalk M x) ⊆
      {IsLocalRing.closedPoint (S.presheaf.stalk x)} := by
    intro p hp
    have hc := h.2 _ (mem_support_fromSpecStalk M x p hp)
    have hg : S.fromSpecStalk x p ⤳ x := by
      change _ ∈ {y | y ⤳ x}
      rw [← Scheme.range_fromSpecStalk]
      exact Set.mem_range_self _
    rw [specializes_iff_mem_closure, hc.closure_eq, Set.mem_singleton_iff] at hg
    apply (S.fromSpecStalk x).isEmbedding.injective
    exact hg.symm.trans Scheme.fromSpecStalk_closedPoint.symm
  exact (Set.subset_singleton_iff_eq.mp hs).resolve_left fun hempty =>
    not_subsingleton _ (Module.support_eq_empty_iff.mp hempty)

end Langlands.AlgebraicGeometry.Defect
