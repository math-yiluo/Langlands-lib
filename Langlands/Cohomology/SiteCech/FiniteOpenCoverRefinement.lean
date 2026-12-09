import Langlands.Cohomology.SiteCech.FiniteOpenCoverComparison

/-! # Restriction between finite open covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Simplicial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v u' v' w w'

namespace Langlands.Cohomology.ComplexDerivedComparison

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]
  [HasDerivedCategory.{w} A]
variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
variable {C D : A ⥤ CochainComplex B ℕ} [C.Additive] [D.Additive]
  [∀ j, PreservesFiniteLimits (term C j)] [∀ j, PreservesFiniteLimits (term D j)]

/-- A degree-zero comparison extends to all degrees on coefficients acyclic for both
families of term functors, provided the complexes of injective coefficients are acyclic
in positive degrees. -/
theorem isIso_homologyMap_of_isIso_zero (ρ : C ⟶ D)
    (h₀ : ∀ F, IsIso (HomologicalComplex.homologyMap (ρ.app F) 0))
    (hC : ∀ (I : A) [Injective I] n, IsZero ((C.obj I).homology (n + 1)))
    (hD : ∀ (I : A) [Injective I] n, IsZero ((D.obj I).homology (n + 1)))
    (n : ℕ) {F : A} (hFC : TermAcyclic C F) (hFD : TermAcyclic D F) :
    IsIso (HomologicalComplex.homologyMap (ρ.app F) n) := by
  induction n generalizing F with
  | zero => exact h₀ F
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι F)))
      (show Mono (Injective.ι F) from inferInstance)
      (show Epi (cokernel.π (Injective.ι F)) from inferInstance)
    have hQ (K : A ⥤ CochainComplex B ℕ) [K.Additive] (hFK : TermAcyclic K F) :
        TermAcyclic K S.X₃ := by
      intro j m
      exact (DerivedPlus.rightDerived_exact₃ (term K j) hS (m + 1) (m + 1 + 1) rfl)
        |>.isZero_of_both_isZero ((term K j).isZero_rightDerived_obj_injective_succ m
          (Injective.under F)) (hFK j (m + 1))
    have hSC : (S.map C).ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun j => DerivedPlus.shortExact_map_of_isZero_rightDerived_one (term C j) hS (hFC j 0))
    have hSD : (S.map D).ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun j => DerivedPlus.shortExact_map_of_isZero_rightDerived_one (term D j) hS (hFD j 0))
    let φ : S.map C ⟶ S.map D :=
      ShortComplex.homMk (ρ.app S.X₁) (ρ.app S.X₂) (ρ.app S.X₃)
        (ρ.naturality S.f).symm (ρ.naturality S.g).symm
    let a := HomologicalComplex.homologyMap φ.τ₂ n
    let b := HomologicalComplex.homologyMap φ.τ₃ n
    let c := HomologicalComplex.homologyMap φ.τ₁ (n + 1)
    let δC := hSC.δ n (n + 1) rfl
    let δD := hSD.δ n (n + 1) rfl
    let ψ : ComposableArrows.mk₂ (HomologicalComplex.homologyMap (S.map C).g n) δC ⟶
        ComposableArrows.mk₂ (HomologicalComplex.homologyMap (S.map D).g n) δD :=
      ComposableArrows.homMk₂ a b c
        (by
          change HomologicalComplex.homologyMap (S.map C).g n ≫ b =
            a ≫ HomologicalComplex.homologyMap (S.map D).g n
          simpa only [a, b, HomologicalComplex.homologyMap_comp] using
            congrArg (fun t => HomologicalComplex.homologyMap t n) φ.comm₂₃.symm)
        (HomologicalComplex.HomologySequence.δ_naturality φ hSC hSD n (n + 1) rfl)
    have ha : IsIso a := by
      change IsIso (HomologicalComplex.homologyMap (ρ.app (Injective.under F)) n)
      cases n with
      | zero => exact h₀ _
      | succ n => exact (hC _ n).isIso (hD _ n) _
    have hb : IsIso b := ih (hQ C hFC) (hQ D hFD)
    exact Abelian.isIso_of_epi_of_isIso ψ
      (hSC.homology_exact₃ n (n + 1) rfl).exact_toComposableArrows
      (hSD.homology_exact₃ n (n + 1) rfl).exact_toComposableArrows
      (hSC.epi_δ n (n + 1) rfl (hC (Injective.under F) n))
      (hSD.epi_δ n (n + 1) rfl (hD (Injective.under F) n))
      (IsIso.epi_of_iso a) hb

end Langlands.Cohomology.ComplexDerivedComparison

namespace Langlands.Cohomology.SiteCech

variable {X : TopCat.{u}} {k : ℕ} (U V : Fin k → Opens X)
  (hU : ∀ x : X, ∃ i : Fin k, x ∈ U i) (hV : ∀ x : X, ∃ i : Fin k, x ∈ V i)
  (hUV : ∀ i, U i ≤ V i) (R : Type u) [CommRing R]

set_option quotPrecheck false
set_option hygiene false in
local notation "J" => Opens.grothendieckTopology X
set_option hygiene false in
local notation "A" => Sheaf J (ModuleCat.{u} R)
set_option hygiene false in
local notation "arrow(" W "," hW ")" =>
  FiniteBasisCover.presheafArrow.{u, u, u, u} J (id : Opens X → Opens X) (finiteOpenCover W hW)
set_option hygiene false in
local notation "Cech(" W "," hW ")" => cochainComplexFunctor J R arrow(W,hW)
set_option hygiene false in
local notation "P(" W "," hW ")" => finiteOpenCoverCechPresentation W hW

/-- Inclusion between the intersections for the same tuple in two covers. -/
def openTupleRefinement (n : ℕ) (i : Fin ((P(U,hU)).size n)) :
    (P(U,hU)).index n i ⟶ (P(V,hV)).index n i := homOfLE (by
  intro x hx
  change x ∈ ⋂ j, (U (((Fintype.equivFin _).symm i) j) : Set X) at hx
  change x ∈ ⋂ j, (V (((Fintype.equivFin _).symm i) j) : Set X)
  exact Set.mem_iInter.mpr fun j => hUV _ (Set.mem_iInter.mp hx j))

private def refinementArrow : arrow(U,hU) ⟶ arrow(V,hV) :=
  Arrow.homMk
    (Sigma.desc fun i : Fin k => shrinkYoneda.{u}.map (homOfLE (hUV i)) ≫
      Sigma.ι (fun j : Fin k => shrinkYoneda.{u}.obj (V j)) i)
    (𝟙 _) (by
      apply Sigma.hom_ext
      intro i
      change Sigma.ι (fun j : Fin k => shrinkYoneda.{u}.obj (U j)) i ≫
          (Sigma.desc fun i : Fin k => shrinkYoneda.{u}.map (homOfLE (hUV i)) ≫
            Sigma.ι (fun j : Fin k => shrinkYoneda.{u}.obj (V j)) i) ≫
          (Sigma.desc fun i : Fin k => shrinkYoneda.{u}.map (homOfLE (le_top : V i ≤ ⊤))) =
        Sigma.ι (fun j : Fin k => shrinkYoneda.{u}.obj (U j)) i ≫
          (Sigma.desc fun i : Fin k => shrinkYoneda.{u}.map (homOfLE (le_top : U i ≤ ⊤))) ≫ 𝟙 _
      simp only [Category.comp_id, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
        Category.assoc, ← shrinkYoneda.map_comp]
      rfl)

private def refinementNerve :
    freeAugmentedCechNerve J R arrow(U,hU) ⟶ freeAugmentedCechNerve J R arrow(V,hV) :=
  (SimplicialObject.Augmented.whiskeringObj _ _ (freeSheafFunctor J R)).map
    (Arrow.mapAugmentedCechNerve (refinementArrow U V hU hV hUV))

/-- Restriction on Čech cochains for a termwise inclusion of covers. -/
def finiteOpenCoverCochainsRestriction : Cech(V,hV) ⟶ Cech(U,hU) :=
  Functor.whiskerLeft (linearYoneda R A) (Functor.whiskerRight
    ((Functor.whiskeringLeft _ _ _).map (refinementNerve U V hU hV hUV R).left.rightOp)
    (AlgebraicTopology.alternatingCofaceMapComplex _))

private def tupleNerveι (W : Fin k → Opens X) (hW : ∀ x : X, ∃ i : Fin k, x ∈ W i)
    (n : ℕ) (i : Fin ((P(W,hW)).size n)) :
    shrinkYoneda.{u}.obj ((P(W,hW)).index n i) ⟶ (arrow(W,hW)).cechNerve.obj (op ⦋n⦌) :=
  Sigma.ι (fun j => shrinkYoneda.{u}.obj ((P(W,hW)).index n j)) i ≫ ((P(W,hW)).iso n).inv

private def tupleProjection (W : Fin k → Opens X) (hW : ∀ x : X, ∃ i : Fin k, x ∈ W i)
    (n : ℕ) (i : Fin ((P(W,hW)).size n)) (j : Fin (n + 1)) :
    (P(W,hW)).index n i ⟶ W (((Fintype.equivFin (Fin (n + 1) → Fin k)).symm i) j) :=
  homOfLE (fun _ hx => Set.mem_iInter.mp hx j)

private theorem tupleNerveι_comp_π (W : Fin k → Opens X)
    (hW : ∀ x : X, ∃ i : Fin k, x ∈ W i)
    (n : ℕ) (i : Fin ((P(W,hW)).size n)) (j : Fin (n + 1)) :
    tupleNerveι W hW n i ≫ WidePullback.π (fun _ : Fin (n + 1) => (arrow(W,hW)).hom) j =
      shrinkYoneda.{u}.map (tupleProjection W hW n i j) ≫
        Sigma.ι (fun a : Fin k => shrinkYoneda.{u}.obj (W a))
          (((Fintype.equivFin (Fin (n + 1) → Fin k)).symm i) j) := by
  unfold tupleNerveι finiteOpenCoverCechPresentation
  rw [Category.assoc]
  erw [FiniteBasisCover.cechPresentationOfCones_ι_inv_π]
  rfl

private theorem tupleNerveι_comp_base (W : Fin k → Opens X)
    (hW : ∀ x : X, ∃ i : Fin k, x ∈ W i)
    (n : ℕ) (i : Fin ((P(W,hW)).size n)) :
    tupleNerveι W hW n i ≫ WidePullback.base (fun _ : Fin (n + 1) => (arrow(W,hW)).hom) =
      shrinkYoneda.{u}.map (homOfLE (le_top : (P(W,hW)).index n i ≤ ⊤)) := by
  unfold tupleNerveι finiteOpenCoverCechPresentation
  rw [Category.assoc]
  erw [FiniteBasisCover.cechPresentationOfCones_ι_inv_base]
  rfl

private theorem tupleNerveι_comp_refinement (n : ℕ) (i : Fin ((P(U,hU)).size n)) :
    tupleNerveι U hU n i ≫ (Arrow.mapCechNerve (refinementArrow U V hU hV hUV)).app (op ⦋n⦌) =
      shrinkYoneda.{u}.map (openTupleRefinement U V hU hV hUV n i) ≫ tupleNerveι V hV n i := by
  apply WidePullback.hom_ext
  · intro j
    change Fin (n + 1) at j
    simp only [Category.assoc, Arrow.mapCechNerve_app, WidePullback.lift_π]
    erw [← Category.assoc (tupleNerveι U hU n i), tupleNerveι_comp_π U hU n i j,
      tupleNerveι_comp_π V hV n i j]
    simp only [Category.assoc, refinementArrow, Arrow.homMk_left, Sigma.ι_comp_desc,
      ← Functor.map_comp_assoc]
    rfl
  · simp only [Category.assoc, Arrow.mapCechNerve_app, WidePullback.lift_base,
      refinementArrow, Arrow.homMk_right, Category.comp_id]
    erw [tupleNerveι_comp_base U hU n i, tupleNerveι_comp_base V hV n i, ← Functor.map_comp]
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 60000 in
/-- The cochain map restricts sections along the inclusion in every tuple coordinate. -/
theorem finiteOpenCoverCochainTermEquiv_restriction (F : A) (n : ℕ)
    (x : ((Cech(V,hV)).obj F).X n) (i : Fin ((P(U,hU)).size n)) :
    finiteOpenCoverCochainTermEquiv U hU R F n
        (((finiteOpenCoverCochainsRestriction U V hU hV hUV R).app F).f n x) i =
      F.obj.map (openTupleRefinement U V hU hV hUV n i).op
        (finiteOpenCoverCochainTermEquiv V hV R F n x i) := by
  let : HasCoproducts.{0} A := fun _ => Sheaf.instHasColimitsOfShape
  let e (W : Fin k → Opens X) (hW : ∀ x : X, ∃ i : Fin k, x ∈ W i) :=
    (P(W,hW)).freeTermIso J id R n
  let ι (W : Fin k → Opens X) (hW : ∀ x : X, ∃ i : Fin k, x ∈ W i) :=
    Sigma.ι (fun j : Fin ((P(W,hW)).size n) => (freeSheafFunctor J R).obj
      (shrinkYoneda.{u}.obj ((P(W,hW)).index n j))) i
  let p := openTupleRefinement U V hU hV hUV n i
  let ψ := freeRepresentableHomEquiv J R ((P(U,hU)).index n i) F
  have hfree := congrArg (freeSheafFunctor J R).map
    (tupleNerveι_comp_refinement U V hU hV hUV n i)
  have hι (W : Fin k → Opens X) (hW : ∀ x : X, ∃ i : Fin k, x ∈ W i) :
      ι W hW ≫ (e W hW).inv = (freeSheafFunctor J R).map (tupleNerveι W hW n i) :=
    FiniteBasisCover.CechPresentation.ι_freeTermIso_inv J id (finiteOpenCover W hW) R
      (P(W,hW)) n i
  let f := (refinementNerve U V hU hV hUV R).left.app (op ⦋n⦌)
  change ψ (ι U hU ≫ (e U hU).inv ≫ f ≫ x) = _
  rw [← Category.assoc (ι U hU), hι U hU]
  change ψ ((freeSheafFunctor J R).map (tupleNerveι U hU n i) ≫
    (freeSheafFunctor J R).map ((Arrow.mapCechNerve (refinementArrow U V hU hV hUV)).app
      (op ⦋n⦌)) ≫ x) = _
  rw [← Functor.map_comp_assoc, hfree, Functor.map_comp, Category.assoc, ← hι V hV]
  exact freeRepresentableHomEquiv_naturality_left J R p F (ι V hV ≫ (e V hV).inv ≫ x)

private theorem refinementNerve_comp_augmentation :
    (refinementNerve U V hU hV hUV R).left.app (op ⦋0⦌) ≫
        (freeCechAugmentation J R arrow(V,hV)).f 0 =
      (freeCechAugmentation J R arrow(U,hU)).f 0 := by
  have hr : (refinementNerve U V hU hV hUV R).right = 𝟙 _ :=
    (freeSheafFunctor J R).map_id _
  simpa only [freeCechAugmentation, AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero,
    hr, Category.comp_id] using
    SimplicialObject.Augmented.w₀ (refinementNerve U V hU hV hUV R)

private theorem cohomologyZeroIsoTargetHom_inv_comp_iCycles {f : Arrow ((Opens X)ᵒᵖ ⥤ Type u)}
    [QuasiIso (freeCechAugmentation J R f)] (F : A) :
    ((cohomologyZeroIsoTargetHom J R f).inv.app F ≫
      ((cochainComplexFunctor J R f).obj F).isoHomologyπ₀.inv) ≫
        ((cochainComplexFunctor J R f).obj F).iCycles 0 =
      ModuleCat.ofHom (Linear.leftComp R F ((freeCechAugmentation J R f).f 0)) := by
  change ((_ ≫ ((cochainComplexFunctor J R f).obj F).isoHomologyπ₀.hom) ≫ _) ≫ _ = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  refine HomologicalComplex.liftCycles_i _ _ 1 (by simp) ?_
  ext g
  let ε := freeCechAugmentation J R f
  have hd (t : (freeCechChainComplex J R f).X 0 ⟶ F) :
      ((cochainComplexFunctor J R f).obj F).d 0 1 t =
        (freeCechChainComplex J R f).d 1 0 ≫ t := by
    have h := (cochainComplexIsoLinearYoneda R J f F).hom.comm 0 1
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h).symm t
  change ((cochainComplexFunctor J R f).obj F).d 0 1 (ε.f 0 ≫ g) = 0
  rw [hd, ← Category.assoc, ← ε.comm]
  simp

private instance (W : Fin k → Opens X) (hW : ∀ x : X, ∃ i : Fin k, x ∈ W i) :
    Presheaf.IsLocallySurjective J (arrow(W,hW)).hom :=
  (finiteOpenCover W hW).presheafArrow_isLocallySurjective J id

private instance (W : Fin k → Opens X) (hW : ∀ x : X, ∃ i : Fin k, x ∈ W i) :
    QuasiIso (freeCechAugmentation J R arrow(W,hW)) :=
  quasiIso_freeCechAugmentation_of_locally_surjective J R arrow(W,hW)

private theorem isIso_finiteOpenCoverCochainsRestriction_zero (F : A) :
    IsIso (HomologicalComplex.homologyMap
      ((finiteOpenCoverCochainsRestriction U V hU hV hUV R).app F) 0) := by
  let C := (Cech(V,hV)).obj F
  let D := (Cech(U,hU)).obj F
  let ρ := (finiteOpenCoverCochainsRestriction U V hU hV hUV R).app F
  let eV : C.homology 0 ≅ (targetHom J R arrow(V,hV)).obj F :=
    (cohomologyZeroIsoTargetHom J R arrow(V,hV)).app F
  let eU : D.homology 0 ≅ (targetHom J R arrow(V,hV)).obj F :=
    (cohomologyZeroIsoTargetHom J R arrow(U,hU)).app F
  have key : (eV.inv ≫ C.isoHomologyπ₀.inv) ≫ HomologicalComplex.cyclesMap ρ 0 =
      eU.inv ≫ D.isoHomologyπ₀.inv := by
    apply (cancel_mono (D.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc]
    dsimp only [C, D, eV, eU]
    erw [cohomologyZeroIsoTargetHom_inv_comp_iCycles R (f := arrow(V,hV)) F,
      cohomologyZeroIsoTargetHom_inv_comp_iCycles R (f := arrow(U,hU)) F]
    ext t
    change (refinementNerve U V hU hV hUV R).left.app (op ⦋0⦌) ≫
        (freeCechAugmentation J R arrow(V,hV)).f 0 ≫ t =
      (freeCechAugmentation J R arrow(U,hU)).f 0 ≫ t
    rw [← Category.assoc, refinementNerve_comp_augmentation]
  have he : eV.inv ≫ HomologicalComplex.homologyMap ρ 0 = eU.inv := by
    apply (cancel_mono D.isoHomologyπ₀.inv).mp
    rw [Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality, ← Category.assoc, key]
  have hρ : HomologicalComplex.homologyMap ρ 0 = eV.hom ≫ eU.inv := by
    apply (cancel_epi eV.inv).mp
    rw [he, Iso.inv_hom_id_assoc]
  change IsIso (HomologicalComplex.homologyMap ρ 0)
  rw [hρ]
  infer_instance

/-- If both covers are acyclic for the coefficient sheaf, termwise restriction
induces an isomorphism in every degree. -/
def FiniteOpenCoverRefinementStatement : Prop :=
  ∀ (F : A)
    (_ : ComplexDerivedComparison.TermAcyclic (Cech(V,hV)) F)
    (_ : ComplexDerivedComparison.TermAcyclic (Cech(U,hU)) F) (n : ℕ),
    IsIso (HomologicalComplex.homologyMap
      ((finiteOpenCoverCochainsRestriction U V hU hV hUV R).app F) n)

/-- Termwise restriction is a quasi-isomorphism on coefficients acyclic on both covers. -/
theorem finiteOpenCoverRefinement : FiniteOpenCoverRefinementStatement U V hU hV hUV R := by
  let : HasDerivedCategory A := HasDerivedCategory.standard _
  let : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  intro F hFV hFU n
  exact ComplexDerivedComparison.isIso_homologyMap_of_isIso_zero
    (finiteOpenCoverCochainsRestriction U V hU hV hUV R)
    (isIso_finiteOpenCoverCochainsRestriction_zero U V hU hV hUV R)
    (fun I _ n => isZero_cohomologyFunctor_obj_of_injective R J arrow(V,hV) I n)
    (fun I _ n => isZero_cohomologyFunctor_obj_of_injective R J arrow(U,hU) I n)
    n hFV hFU

end Langlands.Cohomology.SiteCech
