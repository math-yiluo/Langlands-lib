import Langlands.Cohomology.OpenDerivedEvaluation
import Langlands.Cohomology.SiteCech.LocalBoundaries
import Langlands.Cohomology.CompactSoft.AcyclicityProof
import Langlands.Cohomology.SingularCochainSheaf.FlasqueModule
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Langlands.Cohomology.IntervalGluing
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Langlands.Cohomology.ContractibleAcyclicity

/-! # Cohomology of the open subsets of a space computed by one injective resolution

For an injective resolution `I` of a sheaf of modules `F` on a topological space `X`, the
sections of `I` over an open set `U` form a complex whose cohomology `H I n U` is the ordinary
cohomology of `F` restricted to `U` (`isoOrdinary`). With all opens computed by the same
resolution, restriction maps are maps of complexes, and this file proves:

* the Mayer–Vietoris short exact sequence of section complexes for two opens
  (`mvShortComplex_shortExact`) and its consequences `eq_zero_of_res` and `finite_of_mv`;
* positive-degree classes vanish near every point (`exists_res_eq_zero`);
* degree zero is the module of sections of `F` (`φ_bijective`, `φ_naturality`);
* for locally constant functions, positive-degree cohomology vanishes on contractible opens
  (`isZero_H_of_contractible`);
* classes vanishing on the pieces of a finite disjoint open cover vanish
  (`eq_zero_of_res_of_pairwiseDisjoint`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

set_option autoImplicit false

namespace Langlands.Cohomology.OpenMayerVietoris

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {F : TopCat.Sheaf (ModuleCat.{u} R) X}
  (I : InjectiveResolution F)

/-- Restriction from a larger open to a smaller one, as a natural transformation of the
evaluation functors on sheaves. -/
def evalRes {U V : Opens X} (h : V ≤ U) :
    OpenDerivedEvaluation.evaluation U R ⟶ OpenDerivedEvaluation.evaluation V R :=
  Functor.whiskerLeft (sheafToPresheaf _ _)
    ((CategoryTheory.evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).map (homOfLE h).op)

/-- The complex of sections over `U` of the injective resolution `I`. -/
abbrev sectionComplex (U : Opens X) : CochainComplex (ModuleCat.{u} R) ℕ :=
  ((OpenDerivedEvaluation.evaluation U R).mapHomologicalComplex _).obj I.cocomplex

/-- Restriction of sections, as a morphism of complexes. -/
abbrev resC {U V : Opens X} (h : V ≤ U) : sectionComplex I U ⟶ sectionComplex I V :=
  (NatTrans.mapHomologicalComplex (evalRes h) _).app I.cocomplex

theorem resC_f_apply {U V : Opens X} (h : V ≤ U) (n : ℕ) (x : (sectionComplex I U).X n) :
    (resC I h).f n x = (I.cocomplex.X n).obj.map (homOfLE h).op x := rfl

/-- The cohomology of the sections over `U` in degree `n`. -/
abbrev H (n : ℕ) (U : Opens X) : ModuleCat.{u} R := (sectionComplex I U).homology n

/-- Restriction on cohomology. -/
abbrev res (n : ℕ) {U V : Opens X} (h : V ≤ U) : H I n U ⟶ H I n V :=
  HomologicalComplex.homologyMap (resC I h) n

theorem resC_comp {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V) :
    resC I h ≫ resC I h' = resC I (h'.trans h) := by
  ext n x
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, resC_f_apply]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem res_comp (n : ℕ) {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V) :
    res I n h ≫ res I n h' = res I n (h'.trans h) := by
  rw [← HomologicalComplex.homologyMap_comp, resC_comp]

theorem res_comp_apply (n : ℕ) {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V) (c : H I n U) :
    res I n h' (res I n h c) = res I n (h'.trans h) c := by
  rw [← res_comp I n h h', ConcreteCategory.comp_apply]

/-- The cohomology of `sectionComplex I U` is the ordinary cohomology of the restriction of
`F` to `U`. -/
def isoOrdinary (n : ℕ) (U : Opens X) :
    H I n U ≅ (TopologicalDerivedSections.ordinaryCohomology (TopCat.of U) R n).obj
      ((OpenDerivedEvaluation.restrict U R).obj F) :=
  (I.isoRightDerivedObj (OpenDerivedEvaluation.evaluation U R) n).symm ≪≫
    (OpenDerivedEvaluation.rightDerivedEvaluationIso U R n).app F

/-- The cohomology of the sections over the whole space is the ordinary cohomology. -/
def isoOrdinaryTop (n : ℕ) :
    H I n ⊤ ≅ (TopologicalDerivedSections.ordinaryCohomology X R n).obj F :=
  (I.isoRightDerivedObj (OpenDerivedEvaluation.evaluation ⊤ R) n).symm

/-- Over the empty open set every term of the section complex is zero. -/
theorem isZero_sectionComplex_X_bot (n : ℕ) : IsZero ((sectionComplex I ⊥).X n) := by
  change IsZero ((I.cocomplex.X n).obj.obj (op ⊥))
  exact (TopCat.Sheaf.isTerminalOfEmpty (I.cocomplex.X n)).isZero

theorem isZero_H_bot (n : ℕ) : IsZero (H I n ⊥) := by
  exact ShortComplex.isZero_homology_of_isZero_X₂ ((sectionComplex I ⊥).sc n)
    (isZero_sectionComplex_X_bot I n)

theorem resC_f_comp_apply (n : ℕ) {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V)
    (x : (sectionComplex I U).X n) :
    (resC I h').f n ((resC I h).f n x) = (resC I (h'.trans h)).f n x := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, resC_comp]

section MayerVietoris

variable (A B : Opens X)

/-- The product of the section complexes over `A` and over `B`. -/
def prodComplex : CochainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R ((sectionComplex I A).X n × (sectionComplex I B).X n)
  d i j := ModuleCat.ofHom
    (((sectionComplex I A).d i j).hom.prodMap ((sectionComplex I B).d i j).hom)
  shape i j h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext ?_ ?_)
    · change (sectionComplex I A).d i j x.1 = 0
      rw [HomologicalComplex.shape _ i j h]
      rfl
    · change (sectionComplex I B).d i j x.2 = 0
      rw [HomologicalComplex.shape _ i j h]
      rfl
  d_comp_d' i j k _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext ?_ ?_)
    · change ((sectionComplex I A).d i j ≫ (sectionComplex I A).d j k) x.1 = 0
      rw [HomologicalComplex.d_comp_d]
      rfl
    · change ((sectionComplex I B).d i j ≫ (sectionComplex I B).d j k) x.2 = 0
      rw [HomologicalComplex.d_comp_d]
      rfl

/-- The first projection of the product complex. -/
def fstC : prodComplex I A B ⟶ sectionComplex I A where
  f _ := ModuleCat.ofHom (LinearMap.fst R _ _)
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The second projection of the product complex. -/
def sndC : prodComplex I A B ⟶ sectionComplex I B where
  f _ := ModuleCat.ofHom (LinearMap.snd R _ _)
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The first inclusion into the product complex. -/
def inlC : sectionComplex I A ⟶ prodComplex I A B where
  f _ := ModuleCat.ofHom (LinearMap.inl R _ _)
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext rfl
    (show (sectionComplex I B).d i j 0 = 0 from map_zero _))

/-- The second inclusion into the product complex. -/
def inrC : sectionComplex I B ⟶ prodComplex I A B where
  f _ := ModuleCat.ofHom (LinearMap.inr R _ _)
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext
    (show (sectionComplex I A).d i j 0 = 0 from map_zero _)
    rfl)

/-- Restriction from `A ⊔ B` to both pieces. -/
def fC : sectionComplex I (A ⊔ B) ⟶ prodComplex I A B where
  f n := ModuleCat.ofHom (LinearMap.prod ((resC I le_sup_left).f n).hom
    ((resC I le_sup_right).f n).hom)
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext
    (ConcreteCategory.congr_hom ((resC I (le_sup_left : A ≤ A ⊔ B)).comm i j) x)
    (ConcreteCategory.congr_hom ((resC I (le_sup_right : B ≤ A ⊔ B)).comm i j) x))

/-- The difference of the restrictions to `A ⊓ B`. -/
def gC : prodComplex I A B ⟶ sectionComplex I (A ⊓ B) where
  f n := ModuleCat.ofHom (((resC I inf_le_left).f n).hom ∘ₗ LinearMap.fst R _ _ -
    ((resC I inf_le_right).f n).hom ∘ₗ LinearMap.snd R _ _)
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (sectionComplex I (A ⊓ B)).d i j
        ((resC I inf_le_left).f i x.1 - (resC I inf_le_right).f i x.2) =
      (resC I inf_le_left).f j ((sectionComplex I A).d i j x.1) -
        (resC I inf_le_right).f j ((sectionComplex I B).d i j x.2)
    rw [map_sub]
    congr 1
    · exact ConcreteCategory.congr_hom ((resC I (inf_le_left : A ⊓ B ≤ A)).comm i j) x.1
    · exact ConcreteCategory.congr_hom ((resC I (inf_le_right : A ⊓ B ≤ B)).comm i j) x.2)

theorem fC_fstC : fC I A B ≫ fstC I A B = resC I le_sup_left :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem fC_sndC : fC I A B ≫ sndC I A B = resC I le_sup_right :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem inlC_gC : inlC I A B ≫ gC I A B = resC I inf_le_left :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (resC I inf_le_left).f n x - (resC I inf_le_right).f n 0 = (resC I inf_le_left).f n x
    rw [map_zero, sub_zero])

theorem inrC_gC : inrC I A B ≫ gC I A B = -resC I inf_le_right :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (resC I inf_le_left).f n 0 - (resC I inf_le_right).f n x =
      -((resC I inf_le_right).f n x)
    rw [map_zero, zero_sub])

theorem fstC_inlC_add : fstC I A B ≫ inlC I A B + sndC I A B ≫ inrC I A B = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext
    (show x.1 + 0 = x.1 from add_zero _) (show 0 + x.2 = x.2 from zero_add _))

theorem fC_gC : fC I A B ≫ gC I A B = 0 :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (resC I inf_le_left).f n ((resC I le_sup_left).f n x) -
      (resC I inf_le_right).f n ((resC I le_sup_right).f n x) = 0
    rw [resC_f_comp_apply, resC_f_comp_apply, sub_eq_zero])

/-- The Mayer–Vietoris short exact sequence of section complexes. -/
abbrev mvShortComplex : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (fC I A B) (gC I A B) (fC_gC I A B)

theorem mvShortComplex_shortExact : (mvShortComplex I A B).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro y
    constructor
    · intro h
      obtain ⟨c, hc₁, hc₂⟩ := IntervalGluing.exists_glue₂ I.cocomplex n y.1 y.2
        (sub_eq_zero.mp h)
      exact ⟨c, Prod.ext hc₁ hc₂⟩
    · rintro ⟨c, rfl⟩
      exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f n) (fC_gC I A B)) c
  · intro x y h
    exact IntervalGluing.eq_of_rsec_eq₂ I.cocomplex n le_sup_left le_sup_right le_rfl x y
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro t
    have hfl : (I.cocomplex.X n).IsFlasque := CompactSoft.isFlasque_of_injective _
    obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).1
      (hfl.epi (homOfLE (inf_le_left : A ⊓ B ≤ A)).op) t
    refine ⟨((a : (sectionComplex I A).X n), (0 : (sectionComplex I B).X n)), ?_⟩
    change (resC I inf_le_left).f n a - (resC I inf_le_right).f n 0 = t
    rw [map_zero, sub_zero]
    exact ha

/-- The connecting morphism of the Mayer–Vietoris sequence. -/
abbrev mvδ (n : ℕ) : H I n (A ⊓ B) ⟶ H I (n + 1) (A ⊔ B) :=
  (mvShortComplex_shortExact I A B).δ n (n + 1) rfl

theorem eq_zero_of_fstC_sndC (n : ℕ) (p : (prodComplex I A B).homology n)
    (h₁ : HomologicalComplex.homologyMap (fstC I A B) n p = 0)
    (h₂ : HomologicalComplex.homologyMap (sndC I A B) n p = 0) : p = 0 := by
  have key : p = HomologicalComplex.homologyMap (inlC I A B) n
      (HomologicalComplex.homologyMap (fstC I A B) n p) +
      HomologicalComplex.homologyMap (inrC I A B) n
      (HomologicalComplex.homologyMap (sndC I A B) n p) := by
    have := congrArg (fun φ : prodComplex I A B ⟶ prodComplex I A B =>
      HomologicalComplex.homologyMap φ n p) (fstC_inlC_add I A B)
    simp only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_id] at this
    exact this.symm
  rw [key, h₁, h₂, map_zero, map_zero, add_zero]

/-- A class over `A ⊔ B` vanishing on `A` and on `B` comes from the connecting morphism. -/
theorem exists_mvδ_eq (n : ℕ) (c : H I (n + 1) (A ⊔ B))
    (hA : res I (n + 1) le_sup_left c = 0) (hB : res I (n + 1) le_sup_right c = 0) :
    ∃ d, mvδ I A B n d = c := by
  have hS := mvShortComplex_shortExact I A B
  have h0 : HomologicalComplex.homologyMap (fC I A B) (n + 1) c = 0 := by
    apply eq_zero_of_fstC_sndC
    · rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, fC_fstC]
      exact hA
    · rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, fC_sndC]
      exact hB
  exact (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₁ n (n + 1) rfl) c h0

/-- The connecting morphism kills differences of restrictions. -/
theorem mvδ_res_sub (n : ℕ) (a : H I n A) (b : H I n B) :
    mvδ I A B n (res I n inf_le_left a - res I n inf_le_right b) = 0 := by
  have hS := mvShortComplex_shortExact I A B
  have e : res I n inf_le_left a - res I n inf_le_right b =
      HomologicalComplex.homologyMap (gC I A B) n
        (HomologicalComplex.homologyMap (inlC I A B) n a +
          HomologicalComplex.homologyMap (inrC I A B) n b) := by
    rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, inlC_gC,
      inrC_gC, HomologicalComplex.homologyMap_neg, sub_eq_add_neg]
    rfl
  rw [e]
  exact ConcreteCategory.congr_hom (hS.comp_δ n (n + 1) rfl) _

/-- Mayer–Vietoris injectivity: if every class over `A ⊓ B` is a difference of restrictions,
a class of the next degree over `A ⊔ B` vanishing on `A` and on `B` is zero. -/
theorem eq_zero_of_res (n : ℕ) (c : H I (n + 1) (A ⊔ B))
    (hA : res I (n + 1) le_sup_left c = 0) (hB : res I (n + 1) le_sup_right c = 0)
    (hsurj : ∀ d : H I n (A ⊓ B), ∃ a b, d = res I n inf_le_left a - res I n inf_le_right b) :
    c = 0 := by
  obtain ⟨d, rfl⟩ := exists_mvδ_eq I A B n c hA hB
  obtain ⟨a, b, rfl⟩ := hsurj d
  exact mvδ_res_sub I A B n a b

/-- Mayer–Vietoris finiteness. -/
theorem finite_of_mv (n : ℕ) [Finite (H I (n + 1) A)] [Finite (H I (n + 1) B)]
    [Finite (H I n (A ⊓ B))] : Finite (H I (n + 1) (A ⊔ B)) := by
  let Φ : H I (n + 1) (A ⊔ B) →+ H I (n + 1) A × H I (n + 1) B :=
    (res I (n + 1) le_sup_left).hom.toAddMonoidHom.prod
      (res I (n + 1) le_sup_right).hom.toAddMonoidHom
  refine (AddMonoidHom.finite_iff_finite_ker_range Φ).2 ⟨?_, inferInstance⟩
  have hs : (Φ.ker : Set (H I (n + 1) (A ⊔ B))) ⊆ Set.range (mvδ I A B n) := fun c hc =>
    exists_mvδ_eq I A B n c (congrArg Prod.fst hc) (congrArg Prod.snd hc)
  exact ((Set.finite_range _).subset hs).to_subtype

end MayerVietoris

section Locality

/-- A cohomology class of positive degree over `U` vanishes on a neighbourhood of each point
of `U`. -/
theorem exists_res_eq_zero (n : ℕ) {U : Opens X} (c : H I (n + 1) U) {x : X} (hx : x ∈ U) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ res I (n + 1) h c = 0 := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((sectionComplex I U).homologyπ (n + 1))).1 inferInstance c
  have hs : (I.cocomplex.d (n + 1) (n + 2)).hom.app (op U)
      ((sectionComplex I U).iCycles (n + 1) z) = 0 :=
    ConcreteCategory.congr_hom ((sectionComplex I U).iCycles_d (n + 1) (n + 2)) z
  obtain ⟨V, f, ⟨t, ht⟩, hxV⟩ := SiteCech.imageSieve_mem_of_injectiveResolution
    (Opens.grothendieckTopology X) R I n _ hs x hx
  refine ⟨V, f.le, hxV, ?_⟩
  have hz : HomologicalComplex.cyclesMap (resC I f.le) (n + 1) z =
      (sectionComplex I V).toCycles n (n + 1) t := by
    apply (ModuleCat.mono_iff_injective ((sectionComplex I V).iCycles (n + 1))).1 inferInstance
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.toCycles_i, ConcreteCategory.comp_apply]
    exact ht.symm
  change ((sectionComplex I U).homologyπ (n + 1) ≫
    HomologicalComplex.homologyMap (resC I f.le) (n + 1)) z = 0
  rw [HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply, hz, ← ConcreteCategory.comp_apply,
    HomologicalComplex.toCycles_comp_homologyπ]
  rfl

end Locality

section Degree0

theorem exact₀ :
    (ShortComplex.mk (I.ι.f 0) (I.cocomplex.d 0 1) I.ι_f_zero_comp_complex_d).Exact :=
  ShortComplex.exact_of_f_is_kernel _ I.isLimitKernelFork

/-- The augmentation `F ⟶ I⁰` on sections over `U`. -/
def aug (U : Opens X) : F.obj.obj (op U) ⟶ (sectionComplex I U).X 0 :=
  ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0).hom.app (op U)

theorem aug_d (U : Opens X) : aug I U ≫ (sectionComplex I U).d 0 1 = 0 := by
  change (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0) ≫
    I.cocomplex.d 0 1).hom.app (op U) = 0
  rw [Category.assoc, I.ι_f_zero_comp_complex_d, comp_zero]
  rfl

theorem aug_injective (U : Opens X) : Function.Injective (aug I U) := by
  have : Mono ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0) :=
    inferInstance
  have : Mono ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0).hom :=
    (TopCat.Sheaf.forget (ModuleCat.{u} R) X).map_mono
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0)
  exact (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono
    (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0).hom.app (op U)))

theorem aug_naturality {U V : Opens X} (h : V ≤ U) (s : F.obj.obj (op U)) :
    (resC I h).f 0 (aug I U s) = aug I V (F.obj.map (homOfLE h).op s) :=
  (NatTrans.naturality_apply
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0).hom
    (homOfLE h).op s).symm

theorem exists_aug_eq {U : Opens X} (s : (sectionComplex I U).X 0)
    (hs : (sectionComplex I U).d 0 1 s = 0) : ∃ t, aug I U t = s := by
  have hs' : (I.cocomplex.d 0 1).hom.app (op U) s = 0 := hs
  obtain ⟨t, ht⟩ := ModuleFlasque.sections_exact_of_left_exact (exact₀ I) inferInstance s hs'
  refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).hom.hom.app (op U) t, ?_⟩
  rw [← ht]
  change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).hom ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0).hom.app (op U) t =
      _
  rw [Iso.hom_inv_id_assoc]

/-- Sections of `F` over `U` give classes of degree zero. -/
def φ (U : Opens X) : F.obj.obj (op U) ⟶ H I 0 U :=
  (sectionComplex I U).liftCycles (aug I U) 1 (by simp) (aug_d I U) ≫
    (sectionComplex I U).homologyπ 0

theorem iCycles_liftCycles (U : Opens X) (s : F.obj.obj (op U)) :
    (sectionComplex I U).iCycles 0
      ((sectionComplex I U).liftCycles (aug I U) 1 (by simp) (aug_d I U) s) = aug I U s :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.liftCycles_i (sectionComplex I U) (aug I U) 1 (by simp) (aug_d I U)) s

theorem φ_naturality {U V : Opens X} (h : V ≤ U) (s : F.obj.obj (op U)) :
    res I 0 h (φ I U s) = φ I V (F.obj.map (homOfLE h).op s) := by
  have hc := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (resC I h) 0)
    ((sectionComplex I U).liftCycles (aug I U) 1 (by simp) (aug_d I U) s)
  simp only [ConcreteCategory.comp_apply] at hc
  change ((sectionComplex I U).homologyπ 0 ≫ HomologicalComplex.homologyMap (resC I h) 0)
    ((sectionComplex I U).liftCycles (aug I U) 1 (by simp) (aug_d I U) s) =
      (sectionComplex I V).homologyπ 0
        ((sectionComplex I V).liftCycles (aug I V) 1 (by simp) (aug_d I V)
          (F.obj.map (homOfLE h).op s))
  rw [HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective ((sectionComplex I V).iCycles 0)).1 inferInstance
  rw [hc, iCycles_liftCycles, iCycles_liftCycles]
  exact aug_naturality I h s

theorem φ_bijective (U : Opens X) : Function.Bijective (φ I U) := by
  have hπ : Function.Bijective ((sectionComplex I U).homologyπ 0) :=
    ⟨(ModuleCat.mono_iff_injective _).1 inferInstance,
      (ModuleCat.epi_iff_surjective _).1 inferInstance⟩
  have hi : Function.Injective ((sectionComplex I U).iCycles 0) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hl : Function.Bijective
      ((sectionComplex I U).liftCycles (aug I U) 1 (by simp) (aug_d I U)) := by
    refine ⟨fun a b hab => aug_injective I U ?_, fun z => ?_⟩
    · rw [← iCycles_liftCycles, ← iCycles_liftCycles, hab]
    · obtain ⟨t, ht⟩ := exists_aug_eq I ((sectionComplex I U).iCycles 0 z)
        (ConcreteCategory.congr_hom ((sectionComplex I U).iCycles_d 0 1) z)
      exact ⟨t, hi (by rw [iCycles_liftCycles, ht])⟩
  exact hπ.comp hl

end Degree0

section LocallyConstant

open Langlands.Sheaf

variable (R) (M : Type u) [AddCommGroup M] [Module R M]

/-- A point of an open subset `V` of the subspace `U`, viewed in the image of `V` in `X`. -/
def toImage (U : Opens X) (V : Opens (TopCat.of U)) :
    C(V, U.isOpenEmbedding.functor.obj V) where
  toFun x := ⟨x.1.1, x.1, x.2, rfl⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

theorem mem_of_mem_image (U : Opens X) (V : Opens (TopCat.of U)) (y : X)
    (hy : y ∈ U.isOpenEmbedding.functor.obj V) : ∃ h : y ∈ U, (⟨y, h⟩ : U) ∈ V := by
  obtain ⟨a, haV, rfl⟩ := hy
  exact ⟨a.2, haV⟩

/-- A point of the image of `V` in `X`, viewed in `V`. -/
def fromImage (U : Opens X) (V : Opens (TopCat.of U)) :
    C(U.isOpenEmbedding.functor.obj V, V) where
  toFun y := ⟨⟨y.1, (mem_of_mem_image U V y.1 y.2).fst⟩, (mem_of_mem_image U V y.1 y.2).snd⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Locally constant functions on the image of `V` are locally constant functions on `V`. -/
def restrictLCFIsoApp (U : Opens X) (V : Opens (TopCat.of U)) :
    (((OpenDerivedEvaluation.restrict U R).obj
      (LocallyConstantFunctions.sheaf X R M)).obj.obj (op V)) ≅
      (LocallyConstantFunctions.sheaf (TopCat.of U) R M).obj.obj (op V) where
  hom := ModuleCat.ofHom (LocallyConstant.comapₗ R (toImage U V))
  inv := ModuleCat.ofHom (LocallyConstant.comapₗ R (fromImage U V))
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl)

/-- The restriction of the sheaf of locally constant functions to an open subset is the sheaf
of locally constant functions of the subspace. -/
def restrictLCFIso (U : Opens X) :
    (OpenDerivedEvaluation.restrict U R).obj (LocallyConstantFunctions.sheaf X R M) ≅
      LocallyConstantFunctions.sheaf (TopCat.of U) R M :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun V => restrictLCFIsoApp R M U V.unop)
      (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => LocallyConstant.ext fun _ => rfl)))

/-- The cohomology of positive degree of locally constant functions vanishes on contractible
open subsets. -/
theorem isZero_H_of_contractible (J : InjectiveResolution (LocallyConstantFunctions.sheaf X R M))
    (n : ℕ) (U : Opens X) [ContractibleSpace U] : IsZero (H J (n + 1) U) := by
  have : ContractibleSpace (TopCat.of U) := ‹ContractibleSpace U›
  exact (TopologicalDerivedSections.isZero_ordinaryCohomology_of_contractible (X := TopCat.of U)
    (R := R) (M := M) n).of_iso (isoOrdinary J (n + 1) U ≪≫
      (TopologicalDerivedSections.ordinaryCohomology (TopCat.of U) R (n + 1)).mapIso
        (restrictLCFIso R M U))

end LocallyConstant

section Disjoint

theorem isZero_H_of_eq_bot (n : ℕ) {U : Opens X} (h : U = ⊥) : IsZero (H I n U) := by
  subst h
  exact isZero_H_bot I n

theorem resC_refl (U : Opens X) : resC I (le_refl U) = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (I.cocomplex.X n).obj.map (𝟙 (op U)) x = x
    rw [CategoryTheory.Functor.map_id]
    rfl)

theorem res_refl_apply (n : ℕ) {U : Opens X} (h : U ≤ U) (c : H I n U) : res I n h c = c := by
  change HomologicalComplex.homologyMap (resC I (le_refl U)) n c = c
  rw [resC_refl, HomologicalComplex.homologyMap_id]
  rfl

theorem res_eq_zero_of_le (n : ℕ) {U V W : Opens X} (hV : V ≤ U) (hW : W ≤ V) (c : H I n U)
    (hc : res I n hV c = 0) : res I n (hW.trans hV) c = 0 := by
  rw [← res_comp_apply I n hV hW, hc, map_zero]

/-- Over the union of two disjoint open sets, a class of positive degree vanishing on both is
zero. -/
theorem eq_zero_of_res_of_disjoint (n : ℕ) (A B : Opens X) (hAB : A ⊓ B = ⊥)
    (c : H I (n + 1) (A ⊔ B)) (hA : res I (n + 1) le_sup_left c = 0)
    (hB : res I (n + 1) le_sup_right c = 0) : c = 0 :=
  eq_zero_of_res I A B n c hA hB fun _ =>
    ⟨0, 0, (ModuleCat.subsingleton_of_isZero (isZero_H_of_eq_bot I n hAB)).elim _ _⟩

/-- A class of positive degree over `U` vanishes if `U` is covered by finitely many pairwise
disjoint open sets on each of which it vanishes. -/
theorem eq_zero_of_res_of_pairwiseDisjoint {ι : Type*} [DecidableEq ι] (W : ι → Opens X)
    (n : ℕ) (s : Finset ι) (hW : (s : Set ι).PairwiseDisjoint W) {U : Opens X}
    (hU : U ≤ s.sup W) (c : H I (n + 1) U)
    (hc : ∀ i ∈ s, res I (n + 1) (inf_le_left : U ⊓ W i ≤ U) c = 0) : c = 0 := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    exact (ModuleCat.subsingleton_of_isZero (isZero_H_of_eq_bot I (n + 1) (le_bot_iff.mp hU))).elim
      _ _
  | insert a s ha ih =>
    rw [Finset.sup_insert] at hU
    have hW' : (s : Set ι).PairwiseDisjoint W :=
      hW.subset (by simp only [Finset.coe_insert]; exact Set.subset_insert _ _)
    have hdisj : W a ⊓ s.sup W = ⊥ := by
      rw [← disjoint_iff, Finset.disjoint_sup_right]
      intro i hi
      exact hW (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    set A := U ⊓ W a
    set B := U ⊓ s.sup W
    have hAB : A ⊔ B = U := by
      apply le_antisymm (sup_le inf_le_left inf_le_left)
      intro x hx
      rcases Opens.mem_sup.mp (hU hx) with h | h
      · exact Opens.mem_sup.mpr (Or.inl ⟨hx, h⟩)
      · exact Opens.mem_sup.mpr (Or.inr ⟨hx, h⟩)
    have hAB' : A ⊓ B = ⊥ := le_bot_iff.mp (fun x hx => by
      rw [← hdisj]
      exact ⟨hx.1.2, hx.2.2⟩)
    have hB : res I (n + 1) (inf_le_left : B ≤ U) c = 0 := by
      refine ih hW' inf_le_right _ fun i hi => ?_
      rw [res_comp_apply]
      exact res_eq_zero_of_le I (n + 1) inf_le_left (inf_le_inf_right _ inf_le_left) c
        (hc i (Finset.mem_insert_of_mem hi))
    have h0 : res I (n + 1) hAB.le c = 0 := by
      apply eq_zero_of_res_of_disjoint I n A B hAB'
      · rw [res_comp_apply]
        exact hc a (Finset.mem_insert_self a s)
      · rw [res_comp_apply]
        exact hB
    rw [← res_refl_apply I (n + 1) (le_refl U) c, ← res_comp_apply I (n + 1) hAB.le hAB.ge, h0,
      map_zero]

end Disjoint

end Langlands.Cohomology.OpenMayerVietoris
