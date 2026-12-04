import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Koszul
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Duality
import WeilConjectures.AlgebraicGeometry.Cohomology.DualityPairing
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.OfInvertible
import WeilConjectures.AlgebraicGeometry.Cohomology.PushforwardZero

/-! # The two-section resolution of an invertible module -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules ProjectiveSpace

variable {X S : Scheme.{u}}

/-- The projective-line Koszul sequence remains exact under arbitrary pullback.
This sequence is split on each of the two coordinate charts. -/
theorem pullback_projectiveLineKoszul_shortExact (f : X ⟶ ProjectiveLine S) (m : ℤ) :
    ((ProjectiveLine.koszul S m).map (pullback f)).ShortExact := by
  let F := pullback f
  let K := ProjectiveLine.koszul S m
  have : PreservesColimitsOfSize.{0, 0} (pullback f) :=
    (pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
  have hmono : Mono (F.map K.f) := by
    change Mono (F.map (ProjectiveLine.koszulLeft S m))
    refine mono_of_restrict _ (fun i ↦ f ⁻¹ᵁ standardOpen (ULift.{u} (Fin 2)) S i) (by
      rw [← Scheme.Hom.preimage_iSup, iSup_standardOpen, Scheme.Hom.preimage_top]) fun i ↦ ?_
    let G := restrictFunctor (f ⁻¹ᵁ standardOpen (ULift.{u} (Fin 2)) S i).ι
    have hi : IsIso (G.map (F.map (twistMulX (ULift.{u} (Fin 2)) S i m))) :=
      isIso_restrictFunctor_map_pullback_map f _
    rcases ProjectiveLine.ulift_fin_two_cases i with rfl | rfl
    · exact mono_of_mono_fac (show G.map (F.map (ProjectiveLine.koszulLeft S m)) ≫
        G.map (F.map (-biprod.snd)) = G.map (F.map (ProjectiveLine.mulX S m 0)) by
          rw [← G.map_comp, ← F.map_comp, ProjectiveLine.koszulLeft_comp_neg_snd])
    · exact mono_of_mono_fac (show G.map (F.map (ProjectiveLine.koszulLeft S m)) ≫
        G.map (F.map biprod.fst) = G.map (F.map (ProjectiveLine.mulX S m 1)) by
          rw [← G.map_comp, ← F.map_comp, ProjectiveLine.koszulLeft, biprod.lift_fst])
  have hd : IsIso (ProjectiveLine.koszulCokernelDesc S m) := ProjectiveLine.isIso_koszulCokernelDesc S m
  let e₀ : cokernel K.f ≅ K.X₃ := @asIso _ _ _ _ (ProjectiveLine.koszulCokernelDesc S m) hd
  let e : cokernel (F.map K.f) ≅ F.obj K.X₃ :=
    (PreservesCokernel.iso F K.f).symm ≪≫ F.mapIso e₀
  have he : cokernel.π (F.map K.f) ≫ e.hom = F.map K.g := by
    change cokernel.π (F.map K.f) ≫ (PreservesCokernel.iso F K.f).inv ≫ F.map e₀.hom = F.map K.g
    rw [PreservesCokernel.iso_inv, ← Category.assoc, π_comp_cokernelComparison]
    exact (F.map_comp _ _).symm.trans (congrArg F.map (cokernel.π_desc _ _ _))
  have : Epi ((K.map F).g) := by
    change Epi (F.map K.g)
    rw [← he]
    infer_instance
  exact .mk' (ShortComplex.exact_of_g_is_cokernel _
    (IsColimit.ofIsoColimit (cokernelIsCokernel _) (Cofork.ext e he))) hmono inferInstance

/-- If a morphism from an object split by two copies of `B` is surjective on
global sections, the images of a global free generator of `B` in the two
summands generate the global sections of the target. -/
theorem exists_smul_add_smul_of_split {B Q L : X.Modules} (i₀ i₁ : B ⟶ Q) (π₀ π₁ : Q ⟶ B)
    (htotal : π₀ ≫ i₀ + π₁ ≫ i₁ = 𝟙 Q) (α : Q ⟶ L) (hα : Function.Surjective (α.app ⊤))
    {w : Γ(B, ⊤)} (hw : IsFreeGenerator w) (z : Γ(L, ⊤)) :
    ∃ u v : Γ(X, ⊤), z = u • α.app ⊤ (i₀.app ⊤ w) + v • α.app ⊤ (i₁.app ⊤ w) := by
  obtain ⟨r, rfl⟩ := hα z
  obtain ⟨u, hu⟩ := hw.exists_smul_eq (π₀.app ⊤ r)
  obtain ⟨v, hv⟩ := hw.exists_smul_eq (π₁.app ⊤ r)
  have hr : i₀.app ⊤ (π₀.app ⊤ r) + i₁.app ⊤ (π₁.app ⊤ r) = r :=
    congrArg (fun φ : Q ⟶ Q ↦ φ.app ⊤ r) htotal
  refine ⟨u, v, ?_⟩
  rw [← hr, ← hu, ← hv, map_add, Hom.app_smul, Hom.app_smul, Hom.app_smul, Hom.app_smul]

set_option maxHeartbeats 400000 in
/-- If two sections locally generate an invertible module and the first
cohomology of its dual vanishes, two global sections generate the module
of global sections over the ring of global functions. -/
theorem exists_two_generators_sections_of_H_dual (x : X ⟶ S)
    (L : X.Modules) [L.IsInvertible] [Subsingleton (Lᵛ.H 1)]
    (s : ULift.{u} (Fin 2) → Γ(L, ⊤)) (hs : ⨆ i, generatingLocus (s i) = ⊤) :
    ∃ a b : Γ(L, ⊤), ∀ z : Γ(L, ⊤), ∃ u v : Γ(X, ⊤), z = u • a + v • b := by
  obtain ⟨f, -, ε, hε, -⟩ := exists_hom_twistRestrict s (fun i ↦ generatingLocus (s i))
    (fun i ↦ isFreeGenerator_generatingLocus (s i)) x hs
  have := hε
  let F := pullback f
  let K := ProjectiveLine.koszul S (-1)
  have hT := pullback_projectiveLineKoszul_shortExact f (-1)
  obtain ⟨e⟩ := nonempty_dual_twist_iso (ULift.{u} (Fin 2)) S 1
  obtain ⟨e'⟩ := nonempty_pullback_dual_iso f (twist (ULift.{u} (Fin 2)) S 1)
  let eL : F.obj (twist (ULift.{u} (Fin 2)) S (-1)) ≅ Lᵛ :=
    (F.mapIso e).symm ≪≫ e' ≪≫ (dualFunctor X).mapIso (asIso ε).symm.op
  have : Subsingleton ((K.map F).X₁.H 1) := subsingleton_H_of_iso eL.symm 1
  have hg : Function.Surjective ((K.map F).g.app ⊤) := by
    intro t
    obtain ⟨r, hr⟩ := H.surjective_map_g hT 0 ((H.zeroLinearEquiv _).symm t)
    exact ⟨H.zeroLinearEquiv _ r, by
      rw [← H.zeroLinearEquiv_map, hr, LinearEquiv.apply_symm_apply]⟩
  have h3 : K.X₃ = twist (ULift.{u} (Fin 2)) S 1 := by
    change twist (ULift.{u} (Fin 2)) S ((-1 : ℤ) + 1 + 1) = twist (ULift.{u} (Fin 2)) S 1
    norm_num
  let c : F.obj K.X₃ ⟶ L := F.map (eqToHom h3) ≫ ε
  have hc : Function.Surjective (c.app ⊤) := by
    intro z
    refine ⟨(inv c).app ⊤ z, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, IsIso.inv_hom_id, Hom.id_app]
    rfl
  let α : F.obj K.X₂ ⟶ L := (K.map F).g ≫ c
  have hα : Function.Surjective (α.app ⊤) := by
    intro z
    obtain ⟨t, rfl⟩ := hc z
    obtain ⟨r, rfl⟩ := hg t
    exact ⟨r, rfl⟩
  let P := twist (ULift.{u} (Fin 2)) S ((-1 : ℤ) + 1)
  have hP : twist (ULift.{u} (Fin 2)) S 0 = P :=
    congrArg (twist (ULift.{u} (Fin 2)) S) (by norm_num)
  let e₀ : 𝟙_ X.Modules ≅ F.obj P := (pullbackObjUnitIso f).symm ≪≫
    F.mapIso (unitIsoTwistZero (ULift.{u} (Fin 2)) S ≪≫ eqToIso hP)
  let w := e₀.hom.app ⊤ (unitSectionsEquiv ⊤ 1)
  have hw : IsFreeGenerator w := (isFreeGenerator_one ⊤).app_hom e₀
  let i₀ : F.obj P ⟶ F.obj K.X₂ := F.map biprod.inl
  let i₁ : F.obj P ⟶ F.obj K.X₂ := F.map biprod.inr
  let π₀ : F.obj K.X₂ ⟶ F.obj P := F.map biprod.fst
  let π₁ : F.obj K.X₂ ⟶ F.obj P := F.map biprod.snd
  have htotal : π₀ ≫ i₀ + π₁ ≫ i₁ = 𝟙 _ := by
    have h := congrArg F.map (biprod.total (X := P) (Y := P))
    rw [F.map_add, F.map_comp, F.map_comp, F.map_id] at h
    exact h
  exact ⟨α.app ⊤ (i₀.app ⊤ w), α.app ⊤ (i₁.app ⊤ w),
    exists_smul_add_smul_of_split i₀ i₁ π₀ π₁ htotal α hα hw⟩

end Langlands.AbelianScheme
