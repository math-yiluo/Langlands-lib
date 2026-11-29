import Langlands.Sheaf.Equivariant.AnalyticEtaleGaloisTrace
import Langlands.Sheaf.Equivariant.AnalyticEtaleProperRestriction

/-! # Trace of compactly supported sections along an analytic étale Galois cover -/

noncomputable section

universe u v w z

namespace Langlands.Sheaf.Equivariant.Analytic

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite Set TopologicalSpace
open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Sheaf.PointSupport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : LocalizedCategory.{u, v, v} (K := K)} {p : Y ⟶ X}
  {G : Type z} [Group G] [Fintype G] (c : AnalyticGaloisCover G p)
  {R : Type (max u (v + 1) w)} [CommRing R]

private abbrev traceModules (R : Type w) [CommRing R] := ModuleCat.{w} R

local notation "modules" => traceModules R
local notation "post" => EtaleSite.postcomposeEtale c.etale_map
local notation "res" => Functor.sheafPushforwardContinuous (post) modules
  (etaleTopology Y) (etaleTopology X)

private def coverTestPostIso : (post).obj (etaleSelf Y) ≅ c.coverTest where
  hom := MorphismProperty.Over.homMk (𝟙 Y) rfl
  inv := MorphismProperty.Over.homMk (𝟙 Y) (by
    change 𝟙 Y ≫ 𝟙 Y ≫ p = p
    simp)
  hom_inv_id := MorphismProperty.Over.Hom.ext (Category.id_comp (𝟙 Y))
  inv_hom_id := MorphismProperty.Over.Hom.ext (Category.id_comp (𝟙 Y))

private def inverseOpenTestMap (W : Opens (localizedSpaceFunctor.obj X)) :
    (post).obj (openEtaleObject Y ((Opens.map (localizedSpaceFunctor.map p)).obj W)) ⟶ c.coverTest :=
  (post).map (openEtaleToSelf Y ((Opens.map (localizedSpaceFunctor.map p)).obj W)) ≫
    (coverTestPostIso c).hom

private theorem restrictOpen_eq_zero_of_avoidsSupport
    {Z : LocalizedCategory.{u, v, v} (K := K)} [T2Space (localizedSpaceFunctor.obj Z)]
    (L : Type w) [NormedField L] [NormedAlgebra K L]
    (h : ∀ z : (localizedFieldPointFunctor L).obj Z, EtaleSite.PointAxioms L z)
    (surj : Function.Surjective (pointProjection L Z))
    (F : Sheaf (etaleTopology Z) modules) (s : F.obj.obj (op (etaleSelf Z)))
    (U : Opens (localizedSpaceFunctor.obj Z))
    (hU : ∀ z ∈ U, z ∉ etaleUnderlyingSupport L h F.obj s) :
    F.obj.map (openEtaleToSelf Z U).op s = 0 := by
  let A := openEtaleObject Z U
  let sU := F.obj.map (openEtaleToSelf Z U).op s
  let S : Sieve A := {
    arrows _ f := F.obj.map f.op sU = 0
    downward_closed := by
      intro V W a ha b
      rw [op_comp, F.obj.map_comp, ModuleCat.comp_apply]
      change F.obj.map b.op (F.obj.map a.op sU) = 0
      change F.obj.map a.op sU = 0 at ha
      rw [ha, map_zero] }
  have hS : S ∈ etaleTopology Z A := by
    apply mem_etaleTopology_of_jointlySurjective
    intro x
    let z : localizedSpaceFunctor.obj Z := x.val
    obtain ⟨V, f, hzV, hz⟩ :=
      (not_mem_etaleUnderlyingSupport_iff L h (etalePointLifting_of_hausdorff L h) surj
        F.obj s z).mp (hU z x.property)
    let W : Opens (localizedSpaceFunctor.obj Z) :=
      ⟨range (localizedSpaceFunctor.map V.hom), (etaleOpenMap K V.hom V.prop).isOpen_range⟩
    let B := openEtaleObject Z (U ⊓ W)
    let a : B ⟶ A := openEtaleMap Z (homOfLE inf_le_left)
    let b : B ⟶ openEtaleObject Z W := openEtaleMap Z (homOfLE inf_le_right)
    have hwzero : F.obj.map (openEtaleToSelf Z W).op s = 0 :=
      restriction_open_image_eq_zero.{u, v, w} F s V f hz
    have hcomp : a ≫ openEtaleToSelf Z U = b ≫ openEtaleToSelf Z W :=
      etaleSelfIsTerminal.hom_ext _ _
    refine ⟨B, a, ?_, ⟨⟨z, x.property, hzV⟩, ?_⟩⟩
    · change F.obj.map a.op (F.obj.map (openEtaleToSelf Z U).op s) = 0
      rw [← ModuleCat.comp_apply, ← F.obj.map_comp, ← op_comp, hcomp, op_comp, F.obj.map_comp,
        ModuleCat.comp_apply, hwzero, map_zero]
    · apply Subtype.ext
      exact openEtaleMap_apply_val Z (homOfLE inf_le_left) ⟨z, x.property, hzV⟩
  exact isSeparated_of_isSheaf F.property hS (fun _ f hf => by
    change F.obj.map f.op sU = F.obj.map f.op 0
    rw [map_zero]
    exact hf)

private theorem trace_vanishes_on_preimage_of_open
    (F : Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) w} R))
    (W : Opens (localizedSpaceFunctor.obj X)) (s : F.obj.obj (op c.coverTest))
    (hzero : F.obj.map (inverseOpenTestMap c W).op s = 0) :
    F.obj.map (inverseOpenTestMap c W ≫ c.coverToSelf).op (c.traceSections F s) = 0 := by
  let U := (Opens.map (localizedSpaceFunctor.map p)).obj W
  let A := openEtaleObject Y U
  let V := (post).obj A
  let b : V ⟶ c.coverTest := inverseOpenTestMap c W
  change F.obj.map (b ≫ c.coverToSelf).op (c.traceSections F s) = 0
  change F.obj.map b.op s = 0 at hzero
  rw [op_comp, F.obj.map_comp, ModuleCat.comp_apply, c.restrict_traceSections, map_sum]
  apply Finset.sum_eq_zero
  intro g _
  let e := (c.deck g).asIso.hom
  let B : EtaleSite Y := MorphismProperty.Over.mk ⊤ (A.hom ≫ e)
    (etale_comp A.prop (etale_of_isIso e))
  have hB (y : localizedSpaceFunctor.obj B.left) :
      localizedSpaceFunctor.map B.hom y ∈ U := by
    change localizedSpaceFunctor.map p (localizedSpaceFunctor.map (A.hom ≫ e) y) ∈ W
    have he := congrArg (fun k : A.left ⟶ X => localizedSpaceFunctor.map k y)
      ((Category.assoc A.hom e p).trans (congrArg (A.hom ≫ ·) (c.deck_over g)))
    simp only [Functor.map_comp, TopCat.comp_app] at he
    erw [Functor.map_comp, TopCat.comp_app, he]
    exact mem_open_of_openEtale_hom Y (𝟙 A) y
  let l := openEtaleLift Y U B hB
  let d : V ⟶ V := MorphismProperty.Over.homMk l.left (by
    change l.left ≫ A.hom ≫ p = A.hom ≫ p
    rw [← Category.assoc, MorphismProperty.Over.w l]
    change (A.hom ≫ e) ≫ p = A.hom ≫ p
    rw [Category.assoc, c.deck_over])
  have hd : b ≫ c.deckTest g = d ≫ b := by
    apply MorphismProperty.Over.Hom.ext
    change (A.hom ≫ 𝟙 Y) ≫ e = l.left ≫ A.hom ≫ 𝟙 Y
    erw [Category.comp_id]
    exact (MorphismProperty.Over.w l).symm
  rw [← ModuleCat.comp_apply, ← F.obj.map_comp, ← op_comp, hd, op_comp,
    F.obj.map_comp, ModuleCat.comp_apply, hzero, map_zero]

private def traceOnRestrictedSections (F : Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) w} R)) :
    ((res).obj F).obj.obj (op (etaleSelf Y)) →ₗ[R] F.obj.obj (op (etaleSelf X)) :=
  (c.traceSections F).comp (F.obj.map (coverTestPostIso c).inv.op).hom

variable (Lᵧ Lₓ : Type w) [NormedField Lᵧ] [NormedAlgebra K Lᵧ]
  [NormedField Lₓ] [NormedAlgebra K Lₓ]
  [T2Space (localizedSpaceFunctor.obj Y)] [T2Space (localizedSpaceFunctor.obj X)]
  (hY : ∀ y : (localizedFieldPointFunctor Lᵧ).obj Y, EtaleSite.PointAxioms Lᵧ y)
  (hX : ∀ x : (localizedFieldPointFunctor Lₓ).obj X, EtaleSite.PointAxioms Lₓ x)
  (surjY : Function.Surjective (pointProjection Lᵧ Y))
  (surjX : Function.Surjective (pointProjection Lₓ X))

include surjY surjX in
private theorem trace_isCompactlySupported
    (F : Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) w} R))
    (s : ((res) ⋙ etaleCompactSections Lᵧ hY R).obj F) :
    letI := pointTopology Lₓ X
    IsCompactlySupported (etalePoints Lₓ hX) F.obj (traceOnRestrictedSections c F s.val) := by
  let := pointTopology Lₓ X
  obtain ⟨A, hA, hSA⟩ := (exists_isCompact_superset_iff_of_surjective Lᵧ surjY _).mp s.property
  let p₀ := localizedSpaceFunctor.map p
  have hc : IsCompact (p₀ '' A) := hA.image p₀.hom.continuous
  refine (exists_isCompact_superset_iff_of_surjective Lₓ surjX _).2 ⟨_, hc, ?_⟩
  let W : Opens (localizedSpaceFunctor.obj X) := ⟨(p₀ '' A)ᶜ, hc.isClosed.isOpen_compl⟩
  let V := (post).obj (openEtaleObject Y ((Opens.map p₀).obj W))
  let a : V ⟶ etaleSelf X := inverseOpenTestMap c W ≫ c.coverToSelf
  have hzero : ((res).obj F).obj.map (openEtaleToSelf Y ((Opens.map p₀).obj W)).op s.val = 0 :=
    restrictOpen_eq_zero_of_avoidsSupport Lᵧ hY surjY ((res).obj F) s.val _ (fun y hy hys =>
      hy ⟨y, hSA hys, rfl⟩)
  have hz : F.obj.map a.op (traceOnRestrictedSections c F s.val) = 0 := by
    apply trace_vanishes_on_preimage_of_open c F W
    change F.obj.map (inverseOpenTestMap c W).op (F.obj.map (coverTestPostIso c).inv.op s.val) = 0
    rw [← ModuleCat.comp_apply, ← F.obj.map_comp, ← op_comp, inverseOpenTestMap, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    exact hzero
  intro x hx
  by_contra hxc
  obtain ⟨y, hy⟩ := c.surjective x
  have hyW : y ∈ (Opens.map p₀).obj W := by
    change p₀ y ∉ p₀ '' A
    rwa [hy]
  have hxV : x ∈ range (localizedSpaceFunctor.map V.hom) := by
    refine ⟨⟨y, hyW⟩, ?_⟩
    change localizedSpaceFunctor.map
      ((openEtaleObject Y ((Opens.map p₀).obj W)).hom ≫ p) ⟨y, hyW⟩ = x
    erw [Functor.map_comp, TopCat.comp_app, domainι_apply, hy]
  exact ((not_mem_etaleUnderlyingSupport_iff Lₓ hX
    (etalePointLifting_of_hausdorff Lₓ hX) surjX F.obj _ x).2 ⟨V, a, hxV, hz⟩) hx

/-- The finite deck trace sends compactly supported sections on the covering space to
compactly supported sections on the base. -/
def etaleGaloisCompactTrace :
    (res) ⋙ etaleCompactSections Lᵧ hY R ⟶ etaleCompactSections Lₓ hX R where
  app F := ModuleCat.ofHom ((traceOnRestrictedSections c F).restrict
    (fun s hs => trace_isCompactlySupported c Lᵧ Lₓ hY hX surjY surjX F ⟨s, hs⟩))
  naturality F F' f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    change c.traceSections F' (F'.obj.map (coverTestPostIso c).inv.op
        (f.hom.app (op ((post).obj (etaleSelf Y))) s.val)) =
      f.hom.app (op (etaleSiteTop X)) (c.traceSections F (F.obj.map (coverTestPostIso c).inv.op s.val))
    rw [c.traceSections_naturality F f]
    exact congrArg (c.traceSections F') (ConcreteCategory.congr_hom
      (f.hom.naturality (coverTestPostIso c).inv.op) s.val).symm

/-- On underlying sections the compact trace is the finite deck trace after the
identity-test comparison. -/
theorem etaleGaloisCompactTrace_apply
    (F : Sheaf (etaleTopology X) modules) (s : ((res) ⋙ etaleCompactSections Lᵧ hY R).obj F) :
    ((etaleGaloisCompactTrace c Lᵧ Lₓ hY hX surjY surjX).app F s).val =
      c.traceSections F (F.obj.map (coverTestPostIso c).inv.op s.val) := rfl

/-- On compactly supported sections, trace after proper pullback is multiplication by the
order of the deck group. -/
theorem etaleGaloisCompactRestriction_trace :
    etaleCompactSectionsRestriction.{u, v, w} c.etale_map R Lᵧ Lₓ hY hX surjY surjX
        c.isProperMap ≫ etaleGaloisCompactTrace c Lᵧ Lₓ hY hX surjY surjX =
      Fintype.card G • 𝟙 (etaleCompactSections Lₓ hX R) := by
  apply NatTrans.ext
  funext F
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    etaleGaloisCompactTrace_apply, etaleCompactSectionsRestriction_apply]
  let a : (post).obj (etaleSelf Y) ⟶ etaleSelf X := etaleSelfIsTerminal.from _
  change c.traceSections F (F.obj.map (coverTestPostIso c).inv.op (F.obj.map a.op s.val)) =
    Fintype.card G • s.val
  rw [← ModuleCat.comp_apply, ← F.obj.map_comp, ← op_comp]
  have h : (coverTestPostIso c).inv ≫ a = c.coverToSelf :=
    etaleSelfIsTerminal.hom_ext _ _
  rw [h]
  exact c.traceSections_restrict F s.val

end Langlands.Sheaf.Equivariant.Analytic
