import Langlands.Cohomology.IntervalProjection

/-! # The direct image along the cylinder projection of an injective resolution -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.IntervalProjection

open IntervalGluing Langlands.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

omit [AddCommGroup M] in
/-- A locally constant function on the inverse image of an open set of the base is constant
along the interval fibers. -/
theorem exists_eq_comp_proj {V : Opens X}
    (f : LocallyConstant ((Opens.map (proj X)).obj V) M) :
    ∃ g : LocallyConstant V M, ∀ q : (Opens.map (proj X)).obj V, f q = g ⟨q.1.1, q.2⟩ := by
  let s : C(V, (Opens.map (proj X)).obj V) :=
    { toFun := fun y => ⟨(y.1, 0), y.2⟩
      continuous_toFun := ((continuous_subtype_val.prodMk continuous_const)).subtype_mk _ }
  refine ⟨LocallyConstant.comap s f, fun q => ?_⟩
  obtain ⟨⟨y, r⟩, hq⟩ := q
  let c : C(unitInterval, (Opens.map (proj X)).obj V) :=
    { toFun := fun r' => ⟨(y, r'), hq⟩
      continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact (LocallyConstant.comap c f).isLocallyConstant.apply_eq_of_preconnectedSpace r 0

omit [AddCommGroup M] in
theorem comap_proj_injective {V : Opens X} {g g' : LocallyConstant V M}
    (h : ∀ q : (Opens.map (proj X)).obj V, g ⟨q.1.1, q.2⟩ = g' ⟨q.1.1, q.2⟩) : g = g' :=
  LocallyConstant.ext fun y => h ⟨(y.1, 0), y.2⟩

/-- Composition with the projection is a monomorphism of module sheaves. -/
instance mono_comapHom_proj :
    Mono (LocallyConstantFunctions.comapHom R M (proj X)) := by
  have : ∀ U, Mono ((LocallyConstantFunctions.comapHom R M (proj X)).hom.app U) := fun U =>
    (ModuleCat.mono_iff_injective _).2 fun g g' h =>
      comap_proj_injective fun q => LocallyConstant.congr_fun h q
  have : ∀ U, Mono (((sheafToPresheaf _ (ModuleCat.{u} R)).map
      (LocallyConstantFunctions.comapHom R M (proj X))).app U) := this
  have : Mono ((sheafToPresheaf _ (ModuleCat.{u} R)).map
      (LocallyConstantFunctions.comapHom R M (proj X))) :=
    NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ (ModuleCat.{u} R)).mono_of_mono_map this

instance pullback_preservesFiniteLimits {Y Z : TopCat.{u}} (f : Y ⟶ Z) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{u} R) f) := by
  let : ReflectsLimits (forget (ModuleCat.{u} R)) := reflectsLimits_of_reflectsIsomorphisms
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map f) (ModuleCat.{u} R)
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y)

instance pushforward_preservesInjectiveObjects {Y Z : TopCat.{u}} (f : Y ⟶ Z) :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f)

variable (J : InjectiveResolution (LocallyConstantFunctions.sheaf (cyl X) R M))

/-- The degree-zero augmentation of `J`. -/
def aug0 : LocallyConstantFunctions.sheaf (cyl X) R M ⟶ J.cocomplex.X 0 :=
  ((CochainComplex.fromSingle₀Equiv J.cocomplex _) J.ι).1

theorem aug0_comp_d : aug0 J ≫ J.cocomplex.d 0 1 = 0 :=
  ((CochainComplex.fromSingle₀Equiv J.cocomplex _) J.ι).2

/-- The degree-zero augmentation of the direct image of `J`. -/
def pushforwardAug :
    LocallyConstantFunctions.sheaf X R M ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (proj X)).obj (J.cocomplex.X 0) :=
  LocallyConstantFunctions.comapHom R M (proj X) ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (proj X)).map (aug0 J)

/-- The direct image complex. -/
abbrev pushforwardComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℕ :=
  ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) (proj X)).mapHomologicalComplex _).obj J.cocomplex

theorem pushforwardAug_comp_d :
    pushforwardAug J ≫ (pushforwardComplex J).d 0 1 = 0 := by
  rw [pushforwardAug, Category.assoc, Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp,
    aug0_comp_d, Functor.map_zero, comp_zero]

/-- In positive degrees the direct image complex is exact. -/
theorem exact_pushforward_succ (n : ℕ) :
    (ShortComplex.mk _ _ ((pushforwardComplex J).d_comp_d n (n + 1) (n + 2))).Exact := by
  refine (TopologicalLocalExactness.exact_iff_locally _).2 fun V c hc x hx => ?_
  obtain ⟨V', hV'V, hxV', w, hw⟩ := exists_primitive_preimage (J := J) n (U := V) c hc hx
  exact ⟨V', hV'V, hxV', w, hw⟩

/-- At the augmentation the direct image complex is exact. -/
theorem exact_pushforwardAug :
    (ShortComplex.mk _ _ (pushforwardAug_comp_d J)).Exact := by
  refine (TopologicalLocalExactness.exact_iff_locally _).2 fun V c hc x hx => ?_
  obtain ⟨f, hf⟩ := TopologicalLocalExactness.exists_section_of_isLimit_fork
    J.ι_f_zero_comp_complex_d J.isLimitKernelFork _ c hc
  obtain ⟨g, hg⟩ := exists_eq_comp_proj
    (show LocallyConstant ((Opens.map (proj X)).obj V) M from f)
  refine ⟨V, le_rfl, hx, g, ?_⟩
  have hcf : (show LocallyConstant ((Opens.map (proj X)).obj V) M from
      (LocallyConstantFunctions.comapHom R M (proj X)).hom.app (op V) g) =
      (show LocallyConstant ((Opens.map (proj X)).obj V) M from f) :=
    LocallyConstant.ext fun q => (hg q).symm
  have hid : (homOfLE (le_refl V)).op = 𝟙 (op V) := rfl
  change (J.ι.f 0).hom.app _ ((LocallyConstantFunctions.comapHom R M (proj X)).hom.app (op V) g) =
    ((pushforwardComplex J).X 0).obj.map (homOfLE (le_refl V)).op c
  rw [hid, CategoryTheory.Functor.map_id]
  exact (congrArg ((J.ι.f 0).hom.app _) hcf).trans hf

instance mono_pushforwardAug : Mono (pushforwardAug J) := by
  have := Functor.preservesMonomorphisms_of_adjunction
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) (proj X))
  have : Mono (aug0 J) := show Mono (J.ι.f 0) from inferInstance
  unfold pushforwardAug
  infer_instance

/-- The direct image of an injective resolution of the locally constant sheaf on the cylinder
is an injective resolution of the locally constant sheaf on the base. -/
def pushforwardResolution : InjectiveResolution (LocallyConstantFunctions.sheaf X R M) where
  cocomplex := pushforwardComplex J
  injective n := (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (proj X)).injective_obj_of_injective
    (J.injective n)
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨pushforwardAug J, pushforwardAug_comp_d J⟩
  quasiIso := ⟨fun n => by
    rcases n with _ | n
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨exact_pushforwardAug J, mono_pushforwardAug J⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · change 𝟙 (LocallyConstantFunctions.sheaf X R M) ≫ pushforwardAug J =
            (((CochainComplex.fromSingle₀Equiv (pushforwardComplex J)
              (LocallyConstantFunctions.sheaf X R M)).symm
              ⟨pushforwardAug J, pushforwardAug_comp_d J⟩).f 0 :
                LocallyConstantFunctions.sheaf X R M ⟶ _) ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]
          exact (congrArg Subtype.val ((CochainComplex.fromSingle₀Equiv (pushforwardComplex J)
            (LocallyConstantFunctions.sheaf X R M)).apply_symm_apply
              ⟨pushforwardAug J, pushforwardAug_comp_d J⟩)).symm
        · change 𝟙 _ ≫ (pushforwardComplex J).d 0 1 = (pushforwardComplex J).d 0 1 ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]
      all_goals first
        | rfl
        | exact (pushforwardComplex J).shape 0 0 (fun h : 0 + 1 = 0 => Nat.succ_ne_zero 0 h)
    · rw [quasiIsoAt_iff_exactAt]
      · exact (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n)
          (by simp only [CochainComplex.next]; rfl)).2 (exact_pushforward_succ J n)
      · apply CochainComplex.exactAt_succ_single_obj⟩

end Langlands.Cohomology.IntervalProjection
