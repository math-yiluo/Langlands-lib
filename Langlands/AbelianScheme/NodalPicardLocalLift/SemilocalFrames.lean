import Langlands.AnthropicFLT.Definitions.Def_AlgebraicGeometry_ModulesSectionsTensor
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import WeilConjectures.AlgebraicGeometry.Modules.PicardAffine

/-! # Frames near finite fibres

An invertible module has a frame near any finite set contained in one affine open. For a finite
morphism this gives a frame on the entire inverse image of some neighbourhood of a given point.
-/

universe u v

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme.NodalPicardLocalLift

open Scheme.Modules

variable {X : Scheme.{u}} {U : X.Opens} {L : X.Modules}

private def generatesAt (s : Γ(L, U)) (x : X) : Prop :=
  ∃ (V : X.Opens) (_ : x ∈ V) (hV : V ≤ U),
    IsFreeGenerator (L.presheaf.map (homOfLE hV).op s)

private lemma generatesAt_of_smul {e m : Γ(L, U)} {a : Γ(X, U)} {x : X}
    (he : IsFreeGenerator e) (hm : m = a • e) (hx : x ∈ X.basicOpen a) :
    generatesAt m x := by
  refine ⟨_, hx, X.basicOpen_le a, ?_⟩
  have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le a)).op a) :=
    X.toRingedSpace.isUnit_res_basicOpen a
  obtain ⟨v, hv⟩ := hu
  rw [hm, map_smul, ← hv]
  exact (he.map (X.basicOpen_le a)).units_smul v

private lemma generatesAt_of_restrict {s : Γ(L, U)} {V : X.Opens} {x : X} (hV : V ≤ U)
    (h : generatesAt (L.presheaf.map (homOfLE hV).op s) x) : generatesAt s x := by
  obtain ⟨W, hx, hW, hgen⟩ := h
  exact ⟨W, hx, hW.trans hV, by simpa only [presheaf_map_map_apply,
    homOfLE_comp] using hgen⟩

private lemma mem_basicOpen_add {a b : Γ(X, U)} {x : X}
    (ha : x ∈ X.basicOpen a) (hb : x ∉ X.basicOpen b) : x ∈ X.basicOpen (a + b) := by
  have hx : x ∈ U := X.basicOpen_le a ha
  rw [X.mem_basicOpen a x hx] at ha
  rw [X.mem_basicOpen b x hx] at hb
  rw [X.mem_basicOpen (a + b) x hx, map_add]
  have heq : X.presheaf.germ U x hx a = (X.presheaf.germ U x hx a +
      X.presheaf.germ U x hx b) + (-X.presheaf.germ U x hx b) := by abel
  rw [heq] at ha
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add ha).resolve_right (by simpa using hb)

private lemma exists_section_generatingAt (L : X.Modules) [SheafOfModules.IsInvertible.{u,u,u} L]
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) : ∃ s : Γ(L, U), generatesAt s x := by
  have := SheafOfModules.IsInvertible.isFiniteLocallyFree L
  have := SheafOfModules.IsFiniteLocallyFree.isLocallyFree L
  have := SheafOfModules.instIsQuasicoherentOfIsLocallyFree L
  obtain ⟨a, hxa, e, he⟩ := exists_isFreeGenerator_basicOpen L hU hx
  obtain ⟨n, s, hs⟩ := exists_map_eq_pow_smul_of_isAffineOpen L hU a e
  have hu : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le a)).op a) ^ n) :=
    (X.toRingedSpace.isUnit_res_basicOpen a).pow n
  obtain ⟨v, hv⟩ := hu
  refine ⟨s, _, hxa, X.basicOpen_le a, ?_⟩
  rw [hs, ← hv]
  exact he.units_smul v

private lemma exists_section_generatingAt_finite (L : X.Modules)
    [SheafOfModules.IsInvertible.{u,u,u} L] (hU : IsAffineOpen U) {F : Set X}
    (hF : F.Finite) (hFU : F ⊆ U) : ∃ s : Γ(L, U), ∀ x ∈ F, generatesAt s x := by
  classical
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ hx ↦ hx.elim⟩
  | @insert y F _ hF ih =>
    have hy : y ∈ U := hFU (Set.mem_insert _ _)
    obtain ⟨s, hs⟩ := ih (fun _ hx ↦ hFU (Set.mem_insert_of_mem _ hx))
    by_cases hsy : generatesAt s y
    · exact ⟨s, fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hsy) (hs x)⟩
    obtain ⟨m, hm⟩ := exists_section_generatingAt L hU hy
    -- Keep the correction small at points that do not generize `y`.
    let A : Set X := {x ∈ F | ¬ x ⤳ y}
    have hA : A.Finite := hF.subset fun _ hx ↦ hx.1
    have hyA : y ∉ closure A := by
      have heq : (⋃ x ∈ A, ({x} : Set X)) = A := by ext x; simp
      rw [← heq, hA.closure_biUnion]
      simp only [Set.mem_iUnion, not_exists]
      exact fun x hx hxy ↦ hx.2 (specializes_iff_mem_closure.mpr hxy)
    let O : X.Opens := ⟨(closure A)ᶜ, isClosed_closure.isOpen_compl⟩
    obtain ⟨a, haO, hya⟩ := hU.exists_basicOpen_le (V := O) ⟨y, hyA⟩ hy
    have hy' : generatesAt (s + a • m) y := by
      obtain ⟨V, hyV, hVU, hmV⟩ := hm
      let aV := X.presheaf.map (homOfLE hVU).op a
      obtain ⟨b, hb⟩ := hmV.exists_smul_eq (L.presheaf.map (homOfLE hVU).op s)
      have hb' : y ∉ X.basicOpen b := fun hyb ↦ hsy (generatesAt_of_restrict hVU
        (generatesAt_of_smul hmV hb.symm hyb))
      have ha' : y ∈ X.basicOpen aV := by
        rw [show aV = _ from rfl, X.basicOpen_res]
        exact ⟨hyV, hya⟩
      apply generatesAt_of_restrict hVU
      refine generatesAt_of_smul hmV (a := aV + b) ?_ (mem_basicOpen_add ha' hb')
      rw [map_add, map_smul, ← hb, add_smul, add_comm]
    refine ⟨s + a • m, fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxF
    · exact hy'
    by_cases hxy : x ⤳ y
    · obtain ⟨V, hyV, hVU, hgen⟩ := hy'
      exact ⟨V, hxy.mem_open V.2 hyV, hVU, hgen⟩
    obtain ⟨V, hxV, hVU, hsV⟩ := hs x hxF
    let aV := X.presheaf.map (homOfLE hVU).op a
    obtain ⟨b, hb⟩ := hsV.exists_smul_eq (L.presheaf.map (homOfLE hVU).op m)
    have hab : x ∉ X.basicOpen (aV * b) := by
      rw [X.basicOpen_mul, show aV = _ from rfl, X.basicOpen_res]
      exact fun h ↦ haO h.1.2 (subset_closure (show x ∈ A from ⟨hxF, hxy⟩))
    have h1 : x ∈ X.basicOpen (1 : Γ(X, V)) := by rwa [X.basicOpen_one]
    apply generatesAt_of_restrict hVU
    refine generatesAt_of_smul hsV (a := 1 + aV * b) ?_ (mem_basicOpen_add h1 hab)
    rw [map_add, map_smul, ← hb, add_smul, one_smul, mul_smul]

/-- An invertible module has a frame on a neighbourhood of a finite set contained in one affine
open. -/
theorem exists_isFreeGenerator_near_finite (L : X.Modules)
    [SheafOfModules.IsInvertible.{u,u,u} L] (hU : IsAffineOpen U) {F : Set X}
    (hF : F.Finite) (hFU : F ⊆ U) :
    ∃ V : X.Opens, F ⊆ V ∧ V ≤ U ∧ ∃ e : Γ(L, V), IsFreeGenerator e := by
  classical
  obtain ⟨s, hs⟩ := exists_section_generatingAt_finite L hU hF hFU
  choose W hxW hWU hgen using fun x : F ↦ hs x x.property
  let V := ⨆ x, W x
  have hVU : V ≤ U := iSup_le hWU
  refine ⟨V, fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW _⟩, hVU,
    L.presheaf.map (homOfLE hVU).op s, ?_⟩
  let S : Sieve V :=
    { arrows A i := IsFreeGenerator (L.presheaf.map i.op (L.presheaf.map (homOfLE hVU).op s))
      downward_closed {A B} i hi j := by
        rw [← presheaf_map_map_apply, ← homOfLE_leOfHom j]
        exact hi.map _ }
  refine isFreeGenerator_of_mem _ (S := S) (fun x hx ↦ ?_) fun A i hi ↦ hi
  obtain ⟨z, hz⟩ := Opens.mem_iSup.mp hx
  refine ⟨_, homOfLE (le_iSup W z), ?_, hz⟩
  change IsFreeGenerator (L.presheaf.map (homOfLE (le_iSup W z)).op
    (L.presheaf.map (homOfLE hVU).op s))
  rw [Scheme.Modules.presheaf_map_map_apply, homOfLE_comp]
  exact hgen z

/-- For a finite morphism `f`, an invertible module on its source admits a frame over the
inverse image of some neighbourhood of any target point. -/
theorem exists_isFreeGenerator_preimage {Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (L : X.Modules) [SheafOfModules.IsInvertible.{u,u,u} L] (y : Y) :
    ∃ W : Y.Opens, y ∈ W ∧ ∃ e : Γ(L, f ⁻¹ᵁ W), IsFreeGenerator e := by
  obtain ⟨W₀, hW₀, hy₀, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let F : Set X := f ⁻¹' {y}
  have hFU : F ⊆ f ⁻¹ᵁ W₀ := fun x hx ↦ by
    change f x ∈ W₀
    exact (Set.mem_singleton_iff.mp hx).symm ▸ hy₀
  obtain ⟨V, hFV, _, e, he⟩ := exists_isFreeGenerator_near_finite L (hW₀.preimage f)
    (f.finite_preimage_singleton y) hFU
  let W : Y.Opens := ⟨(f '' (V : Set X)ᶜ)ᶜ, (f.isClosedMap _ V.2.isClosed_compl).isOpen_compl⟩
  have hy : y ∈ W := fun ⟨x, hxV, hxy⟩ ↦ hxV (hFV (Set.mem_singleton_iff.mpr hxy))
  have hW : f ⁻¹ᵁ W ≤ V := fun x hx ↦ by
    by_contra hxV
    exact hx ⟨x, hxV, rfl⟩
  exact ⟨W, hy, _, he.map hW⟩

/-- Finitely many finite morphisms with invertible modules on their sources admit simultaneous
frames over the preimages of a single neighbourhood of a target point. -/
theorem exists_frames_preimage {ι : Type v} [Finite ι] {Y : Scheme.{u}} {Z : ι → Scheme.{u}}
    (f : ∀ i, Z i ⟶ Y) (hf : ∀ i, IsFinite (f i)) (L : ∀ i, (Z i).Modules)
    (hL : ∀ i, SheafOfModules.IsInvertible.{u,u,u} (L i)) (y : Y) :
    ∃ W : Y.Opens, y ∈ W ∧
      ∀ i, ∃ e : Γ(L i, f i ⁻¹ᵁ W), IsFrameOn e (f i ⁻¹ᵁ W) := by
  classical
  have (i : ι) : IsFinite (f i) := hf i
  have (i : ι) : SheafOfModules.IsInvertible.{u,u,u} (L i) := hL i
  choose W hyW e he using fun i ↦ exists_isFreeGenerator_preimage (f i) (L i) y
  have hy : y ∈ (⨅ i, W i) := by
    rw [← SetLike.mem_coe, Opens.coe_iInf]
    exact Set.mem_iInter.mpr hyW
  refine ⟨_, hy, fun i ↦ ?_⟩
  have hWi : f i ⁻¹ᵁ (⨅ j, W j) ≤ f i ⁻¹ᵁ W i := fun x hx ↦ iInf_le W i hx
  refine ⟨_, fun _ h _ ↦ (he i).map hWi _ h⟩

end Langlands.AbelianScheme.NodalPicardLocalLift
