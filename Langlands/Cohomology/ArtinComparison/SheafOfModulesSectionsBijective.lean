import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Morphisms of sheaves of modules that are bijective on sections near every point -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace Langlands.Cohomology.ArtinComparison

section Site

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M N : SheafOfModules.{u} R}

/-- A morphism of sheaves of modules is an isomorphism exactly when it is bijective on the
sections over every object of the site. -/
theorem sheafOfModules_isIso_iff_bijective (φ : M ⟶ N) :
    IsIso φ ↔ ∀ X : Cᵒᵖ, Function.Bijective (φ.val.app X).hom := by
  rw [← isIso_iff_of_reflects_iso φ (SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf _),
    NatTrans.isIso_iff_isIso_app]
  exact forall_congr' fun X => (ConcreteCategory.isIso_iff_bijective _).trans Iff.rfl

/-- The restriction maps of a presheaf of modules along isomorphisms are bijective. -/
theorem presheafOfModules_map_bijective {S : Cᵒᵖ ⥤ RingCat.{u}} (P : PresheafOfModules.{u} S)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) [IsIso f] : Function.Bijective (P.map f).hom :=
  ConcreteCategory.bijective_of_isIso (P.presheaf.map f)

end Site

section Top

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {M N K : SheafOfModules.{u} R}

/-- `φ` is bijective on the sections over every open set contained in `V`. -/
def SectionsBijectiveOn (φ : M ⟶ N) (V : Opens T) : Prop :=
  ∀ W : Opens T, W ≤ V → Function.Bijective (φ.val.app (op W)).hom

namespace SectionsBijectiveOn

variable {φ : M ⟶ N} {ψ : N ⟶ K} {V : Opens T}

theorem comp (hφ : SectionsBijectiveOn φ V) (hψ : SectionsBijectiveOn ψ V) :
    SectionsBijectiveOn (φ ≫ ψ) V := fun W hW => (hψ W hW).comp (hφ W hW)

theorem of_comp_right (h : SectionsBijectiveOn (φ ≫ ψ) V) (hψ : SectionsBijectiveOn ψ V) :
    SectionsBijectiveOn φ V := fun W hW =>
  (Function.Bijective.of_comp_iff' (hψ W hW) _).mp (h W hW)

theorem of_comp_left (h : SectionsBijectiveOn (φ ≫ ψ) V) (hφ : SectionsBijectiveOn φ V) :
    SectionsBijectiveOn ψ V := fun W hW =>
  (Function.Bijective.of_comp_iff _ (hφ W hW)).mp (h W hW)

theorem mono (h : SectionsBijectiveOn φ V) {V' : Opens T} (hV : V' ≤ V) :
    SectionsBijectiveOn φ V' := fun W hW => h W (hW.trans hV)

theorem of_eq {φ' : M ⟶ N} (e : φ = φ') (h : SectionsBijectiveOn φ V) :
    SectionsBijectiveOn φ' V :=
  e ▸ h

end SectionsBijectiveOn

theorem sectionsBijectiveOn_of_isIso (φ : M ⟶ N) [IsIso φ] (V : Opens T) :
    SectionsBijectiveOn φ V := fun W _ =>
  (sheafOfModules_isIso_iff_bijective φ).mp inferInstance (op W)

/-- A morphism of opens between equal opens is an isomorphism. -/
theorem isIso_homOfLE_of_ge {W W' : Opens T} (h : W ≤ W') (h' : W' ≤ W) :
    IsIso (homOfLE h) :=
  ⟨⟨homOfLE h', Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Restriction of sections between equal opens is bijective. -/
theorem sheafOfModules_map_homOfLE_bijective (P : SheafOfModules.{u} R) {W W' : Opens T}
    (h : W ≤ W') (h' : W' ≤ W) : Function.Bijective (P.val.map (homOfLE h).op).hom := by
  have := isIso_homOfLE_of_ge h h'
  exact presheafOfModules_map_bijective P.val (homOfLE h).op

/-- Direct image along a continuous map: if `φ` is bijective on sections over the opens
inside the preimage of `V`, its direct image is bijective on sections over the opens
inside `V`. -/
theorem SectionsBijectiveOn.pushforward {T' : TopCat.{u}}
    {R' : Sheaf (Opens.grothendieckTopology T') RingCat.{u}}
    (p : T ⟶ T') [(Opens.map p).IsContinuous (Opens.grothendieckTopology T')
      (Opens.grothendieckTopology T)]
    (ρ : R' ⟶ ((Opens.map p).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology T') (Opens.grothendieckTopology T)).obj R)
    {φ : M ⟶ N} {V : Opens T'} (h : SectionsBijectiveOn φ ((Opens.map p).obj V)) :
    SectionsBijectiveOn ((SheafOfModules.pushforward.{u} ρ).map φ) V := fun W hW =>
  h ((Opens.map p).obj W) ((Opens.map p).monotone hW)

/-- A morphism of sheaves of modules on a space is an isomorphism when every point has an open
neighbourhood over whose open subsets it is bijective on sections. -/
theorem isIso_of_forall_exists_sectionsBijectiveOn (φ : M ⟶ N)
    (h : ∀ x : T, ∃ V : Opens T, x ∈ V ∧ SectionsBijectiveOn φ V) : IsIso φ := by
  choose V hxV hV using h
  rw [sheafOfModules_isIso_iff_bijective]
  rintro ⟨W⟩
  let FM : TopCat.Sheaf AddCommGrpCat.{u} T := ⟨M.val.presheaf, M.isSheaf⟩
  let FN : TopCat.Sheaf AddCommGrpCat.{u} T := ⟨N.val.presheaf, N.isSheaf⟩
  let U : W → Opens T := fun x => W ⊓ V x.1
  let iUW : ∀ x : W, U x ⟶ W := fun x => homOfLE inf_le_left
  have hcover : W ≤ iSup U := fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x, hx⟩, ⟨hx, hxV x⟩⟩
  have hUV : ∀ x : W, U x ≤ V x.1 := fun x => inf_le_right
  have hnat : ∀ {W₁ W₂ : Opens T} (i : W₁ ⟶ W₂) (s : M.val.obj (op W₂)),
      (φ.val.app (op W₁)).hom (M.val.map i.op s) =
        N.val.map i.op ((φ.val.app (op W₂)).hom s) := fun i s =>
    PresheafOfModules.naturality_apply φ.val i.op s
  have hinj : ∀ s t : M.val.obj (op W), (φ.val.app (op W)).hom s = (φ.val.app (op W)).hom t →
      s = t := by
    intro s t hst
    refine TopCat.Sheaf.eq_of_locally_eq' FM U W iUW hcover s t fun x => ?_
    change M.val.map (iUW x).op s = M.val.map (iUW x).op t
    apply (hV x.1 (U x) (hUV x)).1
    rw [hnat, hnat, hst]
  refine ⟨fun s t hst => hinj s t hst, fun b => ?_⟩
  let sf : ∀ x : W, M.val.obj (op (U x)) := fun x =>
    Function.surjInv (hV x.1 (U x) (hUV x)).2 (N.val.map (iUW x).op b)
  have hsf : ∀ x : W, (φ.val.app (op (U x))).hom (sf x) = N.val.map (iUW x).op b := fun x =>
    Function.surjInv_eq (hV x.1 (U x) (hUV x)).2 _
  have hcompat : TopCat.Presheaf.IsCompatible FM.1 U sf := by
    intro x y
    change M.val.map (Opens.infLELeft (U x) (U y)).op (sf x) =
      M.val.map (Opens.infLERight (U x) (U y)).op (sf y)
    apply (hV x.1 (U x ⊓ U y) (inf_le_left.trans (hUV x))).1
    rw [hnat, hnat, hsf, hsf, ← PresheafOfModules.map_comp_apply,
      ← PresheafOfModules.map_comp_apply]
    rfl
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' FM U W iUW hcover sf hcompat
  refine ⟨s, TopCat.Sheaf.eq_of_locally_eq' FN U W iUW hcover _ _ fun x => ?_⟩
  change N.val.map (iUW x).op ((φ.val.app (op W)).hom s) = N.val.map (iUW x).op b
  refine (hnat (iUW x) s).symm.trans ?_
  rw [← hsf x]
  exact congrArg _ (hs x)

end Top

end Langlands.Cohomology.ArtinComparison
