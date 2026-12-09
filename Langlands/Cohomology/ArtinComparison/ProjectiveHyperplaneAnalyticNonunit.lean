import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticKernelCokernel

/-! # The hyperplane equation is a nonunit on its zero locus -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace
open AlgebraicGeometry.SheafOfModules
open Langlands.AlgebraicGeometry.ProjectiveSpace Langlands.AlgebraicGeometry.PointTopology
open Stacks.Ample Stacks.AmpleProjectiveImmersion Stacks.ProjectiveCohomology Stacks.ProjTwistSection

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint
local notation "𝒪[" n "]" => complexHolomorphicRings (P n)
local notation "St[" n ", " x "]" => stalkFunctor (𝒪[n]) x

private abbrev projectiveStalkRing (n : ℕ) (x : complexPoints (P n)) : RingCat :=
  TopCat.Presheaf.stalk (complexHolomorphicRings (P n)).obj x

local notation "R[" n ", " x "]" => projectiveStalkRing n x

private theorem map_eq_zero_of_natIso {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms D] {F G : C ⥤ D} (e : F ≅ G) {X Y : C} (s : X ⟶ Y)
    (h : G.map s = 0) : F.map s = 0 := by
  rw [← cancel_mono (e.hom.app Y), e.hom.naturality, h, comp_zero, zero_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem hyperplaneSectionHom_pullback_eq_zero {n : ℕ} (c : Fin (n + 2) → ℂ)
    (k : Fin (n + 2)) (hk : c k ≠ 0) :
    (Scheme.Modules.pullback (hyperplaneEmbedding c k)).map (hyperplaneSectionHom c) = 0 := by
  let X := Langlands.AlgebraicGeometry.ProjectiveSpace ℂ (n + 1)
  let A := Langlands.AlgebraicGeometry.projectiveSpaceGrading ℂ (n + 1)
  let L : X.Modules := twistingModule A 1
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) ℂ) :=
    MvPolynomial.gradedAlgebra
  let : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    Stacks.AlgebraicGeometry.Tag0B5QAmpleRoute.isInvertibleModule_twistingSheaf_of_adjoin_degree_one
      A (Stacks.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
        (Fin (n + 2)) ℂ) 1
  let Z := zeroScheme X L ((hyperplaneSection c).eval (op ⊤))
  let j := Z.subschemeι
  let i := hyperplaneEmbedding c k
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  let s := hyperplaneSectionHom c
  have hs : s ≫ adj.unit.app L = 0 :=
    section_comp_unit_zeroScheme_eq_zero X L (hyperplaneSection c)
  have hj : (Scheme.Modules.pullback j).map s = 0 := by
    apply (adj.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    rw [adj.unit_naturality]
    exact hs
  have hker : j.ker ≤ i.ker :=
    le_of_eq (Z.ker_subschemeι.trans (projectiveHyperplaneZeroScheme ℂ n c k hk).symm)
  let g := IsClosedImmersion.lift j i hker
  have hg : g ≫ j = i := IsClosedImmersion.lift_fac j i hker
  apply map_eq_zero_of_natIso
    ((Scheme.Modules.pullbackCongr hg).symm ≪≫ (Scheme.Modules.pullbackComp g j).symm)
  rw [Functor.comp_map, hj, Functor.map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The defining section restricts to zero as a morphism on the analytic hyperplane. -/
theorem complexProjectiveHyperplaneSection_pullback_eq_zero {n : ℕ} (c : Fin (n + 2) → ℂ)
    (k : Fin (n + 2)) (hk : c k ≠ 0) :
    (complexModulePullback (complexProjectiveHyperplane c k)).map
      (complexProjectiveHyperplaneSection c) = 0 := by
  let i := complexProjectiveHyperplane c k
  let j := hyperplaneEmbedding c k
  let u := (projModelIso ℂ n).inv
  let v := projModelIso ℂ (n + 1)
  let F := Scheme.Modules.pushforward v.hom
  let a := complexModuleAnalytification (P n)
  let : (complexModuleAnalytificationRightAdjoint (P n)).Additive := ⟨by intros; ext; rfl⟩
  let : a.Additive := (complexModuleAnalytificationAdjunction (P n)).left_adjoint_additive
  have hi : i.left ≫ v.inv = u ≫ j := by
    change (u ≫ j ≫ v.hom) ≫ v.inv = _
    simp
  let e : F ≅ Scheme.Modules.pullback v.inv :=
    (Adjunction.leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction v.inv)
      (Stacks.AlgebraicGeometry.OpenBaseChange.pushforwardEquivalence v).toAdjunction).symm
  let e' : F ⋙ Scheme.Modules.pullback i.left ≅
      Scheme.Modules.pullback j ⋙ Scheme.Modules.pullback u :=
    Functor.isoWhiskerRight e _ ≪≫ Scheme.Modules.pullbackComp i.left v.inv ≪≫
      Scheme.Modules.pullbackCongr hi ≪≫ (Scheme.Modules.pullbackComp u j).symm
  have h : (F ⋙ Scheme.Modules.pullback i.left).map (hyperplaneSectionHom c) = 0 := by
    apply map_eq_zero_of_natIso e'
    rw [Functor.comp_map, hyperplaneSectionHom_pullback_eq_zero c k hk, Functor.map_zero]
  have hAn : (F ⋙ (complexModuleAnalytification (P (n + 1)) ⋙ complexModulePullback i)).map
      (hyperplaneSectionHom c) = 0 := by
    apply map_eq_zero_of_natIso
      (Functor.isoWhiskerLeft F (complexModulePullbackAnalytificationIso i).symm)
    change a.map ((F ⋙ Scheme.Modules.pullback i.left).map (hyperplaneSectionHom c)) = 0
    rw [h, Functor.map_zero]
  unfold complexProjectiveHyperplaneSection
  simp only [Functor.map_comp]
  change _ ≫ (F ⋙ (complexModuleAnalytification (P (n + 1)) ⋙ complexModulePullback i)).map
    (hyperplaneSectionHom c) ≫ _ = 0
  rw [hAn, zero_comp, comp_zero]

/-- In every frame on the stalk of the twisting line at a point of the hyperplane, the coefficient
of the defining section is a nonunit. -/
def ProjectiveHyperplaneAnalyticNonunitStatement : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)), c k ≠ 0 →
  ∀ (y : complexPoints (P n)),
    let x := complexPointMap (complexProjectiveHyperplane c k) y
    ∀ (e : ((St[n + 1, x]).obj (complexProjectiveAnalyticTwistLine (n + 1) 1) : Type)
      ≃ₗ[R[n + 1, x]] (R[n + 1, x] : Type)),
    ¬ IsUnit (sheafSectionStalkScalar (complexRingedSpace (P (n + 1))) x
      (complexProjectiveHyperplaneSection c) e)

set_option backward.isDefEq.respectTransparency false in
theorem projectiveHyperplaneAnalyticNonunit : ProjectiveHyperplaneAnalyticNonunitStatement := by
  intro n c k hk y x e hu
  let i := complexProjectiveHyperplane c k
  let L := complexProjectiveAnalyticTwistLine (n + 1) 1
  let T := St[n + 1, x]
  let D := St[n, y]
  let s := complexProjectiveHyperplaneSection c
  let a : (R[n + 1, x] : Type) := sheafSectionStalkScalar (complexRingedSpace (P (n + 1))) x s e
  let u := LocallyFreeRank.unitStalkLEquiv (𝒪[n + 1]).obj x
  obtain ⟨b, hb⟩ : IsUnit a := hu
  have hs : Function.Surjective (T.map s).hom := by
    intro t
    let r : R[n + 1, x] := e t * ↑b⁻¹
    refine ⟨r • u.symm 1, e.injective ?_⟩
    have ha : e ((T.map s).hom (u.symm 1)) = a := rfl
    rw [map_smul, map_smul, ha, ← hb, smul_eq_mul]
    change (e t * ↑b⁻¹) * (b : R[n + 1, x]) = e t
    rw [mul_assoc]
    simp
  let G := (complexModulePullback i).obj L
  let adj := complexModulePullbackPushforwardAdjunction i
  let η := adj.unit.app L
  let : (complexModulePushforward i).Additive := ⟨by intros; ext; rfl⟩
  let : Epi η := epi_complexModulePullbackPushforward_unit_app i L
  have hη : Function.Surjective (T.map η).hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hzero : s ≫ η = 0 := by
    change s ≫ adj.unit.app L = 0
    rw [← adj.unit_naturality s, complexProjectiveHyperplaneSection_pullback_eq_zero c k hk,
      Functor.map_zero, comp_zero]
  have hsurj : Function.Surjective
      (T.map ((complexModulePushforward i).map (0 : G ⟶ G))).hom := by
    have h : Function.Surjective (T.map (s ≫ η)).hom := by
      rw [Functor.map_comp]
      exact hη.comp hs
    rw [hzero, Functor.map_zero] at h
    rw [Functor.map_zero, Functor.map_zero]
    intro t
    obtain ⟨m, hm⟩ := h t
    exact ⟨0, by simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using hm⟩
  have hemb : IsClosedEmbedding (complexPointMap i) :=
    isClosedEmbedding_schemeClosedPointMap ℂ (S := ℂ) i
  have h : Function.Surjective (D.map (0 : G ⟶ G)).hom :=
    (surjective_stalkMap_complexModulePushforward_iff i hemb.isInducing y (0 : G ⟶ G)).mp hsurj
  obtain ⟨f⟩ := nonempty_complexProjectiveAnalyticTwistStalkEquiv n 1 y
  let f' := (D.mapIso (complexProjectiveHyperplaneAnalyticTwistIso c k 1)).toLinearEquiv.trans f
  obtain ⟨m, hm⟩ := h (f'.symm 1)
  let : IsLocalRing (R[n, y] : Type) := complexHolomorphicStalkIsLocal (P n) y
  apply (one_ne_zero : (1 : R[n, y]) ≠ 0)
  have hf := congrArg f' hm
  simpa only [Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero,
    LinearEquiv.apply_symm_apply] using hf.symm

end Langlands.Cohomology.ArtinComparison
