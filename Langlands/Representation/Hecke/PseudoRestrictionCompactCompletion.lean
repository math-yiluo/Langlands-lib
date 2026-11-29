import Langlands.Representation.Category.SmoothPartAdjunction
import Langlands.Representation.Hecke.HomomorphismSmooth
import Langlands.Representation.Hecke.NormalQuotientPseudo
import Langlands.Representation.Hecke.RegularHomCompactCompletion

/-! # Pseudo-restriction as the smooth part of the compact-open completion -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Hecke.Homomorphism

open Langlands.Algebra CategoryTheory HarishChandraSchwartz MeasureTheory MulOpposite
open HeckeAlgebra (normalizedIndicator)

universe uG uH v

section Pullback

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type uH} [Group H]
  (φ : H →* G)

private abbrev completionPullback {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) :
    Representation ℂ H (CompactCompletion.completion ρ hρ) :=
  (CompactCompletion.representation ρ hρ).comp φ

/-- Pull back the algebraic completion action along the given homomorphism. -/
def compactCompletionPullbackFunctor :
    SmoothRep.{0, uG, v} ℂ G ⥤ Rep.{max uG v} ℂ H where
  obj V := Rep.of (completionPullback φ V.representation V.isSmooth)
  map {V W} f := Rep.ofHom
    { toLinearMap := CompactCompletion.map V.isSmooth W.isSmooth (SmoothRep.hom f)
      isIntertwining' h := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact CompactCompletion.map_translate V.isSmooth W.isSmooth (SmoothRep.hom f) (φ h) x }
  map_id _ := rfl
  map_comp _ _ := rfl

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- The smooth vectors for the restricted completion action, with componentwise maps. -/
def smoothCompletionPullbackFunctor :
    SmoothRep.{0, uG, v} ℂ G ⥤ SmoothRep.{0, uH, max uG v} ℂ H :=
  compactCompletionPullbackFunctor φ ⋙ SmoothRep.smoothPartFunctor ℂ H

end Pullback

section Comparison

variable {G : Type uG} [Group G] [TopologicalSpace G] [T2Space G]
  [NonarchimedeanGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H] [T2Space H]
  [NonarchimedeanGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
  (φ : H →* G) (hφ : Continuous φ)
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)

private abbrev regularOfCompletion :=
  (regularHomCompactCompletionEquiv μG ρ hρ).symm

private theorem regularOfCompletion_translate (h : H)
    (x : CompactCompletion.completion ρ hρ) (b : HeckeAlgebra μG) :
    regularOfCompletion μG ρ hρ (completionPullback φ ρ hρ h x) b =
      regularOfCompletion μG ρ hρ x (rightRepresentation μG φ h⁻¹ b) := by
  have ht := regularHomCompactCompletionEquiv_symm_translate μG ρ hρ (φ h) x b
  have hr : rightRepresentation μG φ h⁻¹ b =
      rightRepresentation μG (MonoidHom.id G) (φ h)⁻¹ b := by
    apply HeckeAlgebra.ext
    intro g
    simp only [rightRepresentation_apply, map_inv, MonoidHom.id_apply]
  rw [hr]
  exact ht

private def regularEvaluation (x : CompactCompletion.completion ρ hρ) :
    HeckeAlgebra μG →ₗ[ℂ] V where
  toFun b := regularOfCompletion μG ρ hρ x b
  map_add' a b := by
    let := NonUnitalModule.regular (HeckeAlgebra μG)
    let := heckeNonUnitalModule μG ρ hρ
    exact (regularOfCompletion μG ρ hρ x).map_add a b
  map_smul' c b := by
    classical
    obtain ⟨K, hK, _, _, hunit⟩ := HeckeAlgebra.finiteFamilyLocalUnits G μG {b} ⊤
    have hb := (hunit b (by simp)).2
    have hcb : (c • b) * normalizedIndicator μG K hK = c • b := by
      rw [smul_mul_assoc, hb]
    change regularOfCompletion μG ρ hρ x (c • b) = c • regularOfCompletion μG ρ hρ x b
    rw [regularHomCompactCompletionEquiv_symm_apply μG ρ hρ x _ ⟨K, hK⟩ hcb,
      regularHomCompactCompletionEquiv_symm_apply μG ρ hρ x b ⟨K, hK⟩ hb,
      map_smul, LinearMap.smul_apply]

private def completionFunctional (L : V →ₗ[ℂ] ℂ) :
    (completionPullback φ ρ hρ).IntertwiningMap (rightRepresentation μG φ).dual where
  toFun x := L.comp (regularEvaluation μG ρ hρ x)
  map_add' x y := by
    apply LinearMap.ext
    intro b
    change L (regularOfCompletion μG ρ hρ (x + y) b) =
      L (regularOfCompletion μG ρ hρ x b) + L (regularOfCompletion μG ρ hρ y b)
    rw [map_add]
    exact L.map_add _ _
  map_smul' c x := by
    classical
    apply LinearMap.ext
    intro b
    obtain ⟨K, hK, _, _, hunit⟩ := HeckeAlgebra.finiteFamilyLocalUnits G μG {b} ⊤
    have hb := (hunit b (by simp)).2
    change L (regularOfCompletion μG ρ hρ (c • x) b) =
      c • L (regularOfCompletion μG ρ hρ x b)
    rw [regularHomCompactCompletionEquiv_symm_apply μG ρ hρ (c • x) b ⟨K, hK⟩ hb,
      regularHomCompactCompletionEquiv_symm_apply μG ρ hρ x b ⟨K, hK⟩ hb]
    exact (L.comp (heckeAction μG ρ hρ b)).map_smul c (x.val ⟨K, hK⟩)
  isIntertwining' h := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro b
    exact congrArg L (regularOfCompletion_translate μG φ ρ hρ h x b)

private abbrev rightTest (a : HeckeAlgebra μH) (b : HeckeAlgebra μG) : HeckeAlgebra μG :=
  letI := rightModule μG μH φ hφ
  op a • b

private theorem regularOfCompletion_heckeAction (a : HeckeAlgebra μH)
    (x : smoothVectors (completionPullback φ ρ hρ)) (b : HeckeAlgebra μG) :
    regularOfCompletion μG ρ hρ
      (heckeAction μH (smoothPart (completionPullback φ ρ hρ))
        (isSmooth_smoothPart _) a x).val b =
      regularOfCompletion μG ρ hρ x.val (rightTest μG μH φ hφ a b) := by
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro L
  let r := rightRepresentation μG φ
  let T : (smoothPart (completionPullback φ ρ hρ)).IntertwiningMap (smoothContragredient r) :=
    smoothMap (completionFunctional μG φ ρ hρ L)
  have hT := integratedAction_intertwiner μH (isSmooth_smoothPart _)
    (isSmooth_smoothContragredient r) T (HeckeAlgebra.toTestFunction μH a) x
  calc
    _ = smoothDualPairing r (heckeAction μH (smoothContragredient r)
        (isSmooth_smoothContragredient r) a (T x)) b :=
      congrArg (fun z : SmoothDual r => smoothDualPairing r z b) hT
    _ = smoothDualPairing r (T x)
        (heckeAction μH r (rightRepresentation_isSmooth μG φ hφ) (haarInversion μH a) b) :=
      heckeAction_smoothDualPairing_haar μH r (rightRepresentation_isSmooth μG φ hφ) a (T x) b
    _ = _ := by
      rw [show rightTest μG μH φ hφ a b =
        heckeAction μH r (rightRepresentation_isSmooth μG φ hφ) (haarInversion μH a) b from
        rightModule_eq_integrated μG μH φ hφ a b]
      rfl

private abbrev pseudoPart :=
  letI := rightModule μG μH φ hφ
  letI := heckeNonUnitalModule μG ρ hρ
  RenardHomFunctors.pseudoPart (regular_commutes_right μG μH φ hφ) (isIdempotented μH) V

private theorem regularOfSmoothCompletion_mem_pseudoPart
    (x : smoothVectors (completionPullback φ ρ hρ)) :
    regularOfCompletion μG ρ hρ x.val ∈ pseudoPart μG μH φ hφ ρ hρ := by
  let := rightModule μG μH φ hφ
  let hσ := isSmooth_smoothPart (completionPullback φ ρ hρ)
  obtain ⟨e, he⟩ := heckeNonUnitalModule_isNondegenerate μH
    (smoothPart (completionPullback φ ρ hρ)) hσ x
  change heckeAction μH (smoothPart (completionPullback φ ρ hρ)) hσ
    (e : HeckeAlgebra μH) x = x at he
  rw [RenardHomFunctors.mem_pseudoPart]
  refine ⟨e, fun b => ?_⟩
  change regularOfCompletion μG ρ hρ x.val (rightTest μG μH φ hφ e b) =
    regularOfCompletion μG ρ hρ x.val b
  exact (regularOfCompletion_heckeAction μG μH φ hφ ρ hρ e x b).symm.trans
    (congrArg (fun y : smoothVectors (completionPullback φ ρ hρ) =>
      regularOfCompletion μG ρ hρ y.val b) he)

set_option maxHeartbeats 800000 in
private theorem smooth_of_regularOfCompletion_mem_pseudoPart (x : CompactCompletion.completion ρ hρ)
    (hx : regularOfCompletion μG ρ hρ x ∈ pseudoPart μG μH φ hφ ρ hρ) :
    x ∈ smoothVectors (completionPullback φ ρ hρ) := by
  classical
  let := rightModule μG μH φ hφ
  let := heckeNonUnitalModule μG ρ hρ
  let := NonUnitalModule.regular (HeckeAlgebra μG)
  let q := regularOfCompletion μG ρ hρ x
  rw [RenardHomFunctors.mem_pseudoPart] at hx
  obtain ⟨e, he⟩ := hx
  obtain ⟨K, hK, _, _, hunit⟩ := HeckeAlgebra.finiteFamilyLocalUnits H μH {↑e} ⊤
  let a := normalizedIndicator μH K hK
  have hae : a * (e : HeckeAlgebra μH) = e := (hunit e (by simp)).1
  have hqa (b : HeckeAlgebra μG) : q (op a • b) = q b := by
    calc
      _ = q (op (e : HeckeAlgebra μH) • (op a • b)) := (he _).symm
      _ = q (op (e : HeckeAlgebra μH) • b) := by rw [← mul_smul, ← op_mul, hae]
      _ = _ := he b
  refine ⟨K, ?_⟩
  intro k
  apply (regularOfCompletion μG ρ hρ).injective
  apply NonUnitalModuleHom.ext
  intro b
  change regularOfCompletion μG ρ hρ (completionPullback φ ρ hρ (k : H) x) b = q b
  rw [regularOfCompletion_translate]
  have hright (b' : HeckeAlgebra μG) : op a • b' =
      heckeAction μH (rightRepresentation μG φ)
        (rightRepresentation_isSmooth μG φ hφ) a b' := by
    rw [rightModule_eq_integrated, haarInversion_normalizedIndicator]
  calc
    _ = q (op a • rightRepresentation μG φ (k : H)⁻¹ b) := (hqa _).symm
    _ = q (op a • b) := by
      rw [hright, hright]
      exact congrArg q (heckeAction_group_of_rightInvariant μH (rightRepresentation μG φ)
        (rightRepresentation_isSmooth μG φ hφ) K hK a
        (HeckeAlgebra.normalizedIndicator_mem_biInvariant μH K hK).2 k⁻¹ b)
    _ = _ := hqa b

end Comparison

section FunctorComparison

variable {G : Type uG} [Group G] [TopologicalSpace G] [T2Space G]
  [NonarchimedeanGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H] [T2Space H]
  [NonarchimedeanGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
  (φ : H →* G) (hφ : Continuous φ)

private def smoothCompletionToPseudo (A : SmoothRep.{0, uG, v} ℂ G) :
    heckeNondegenerateModule μH ((smoothCompletionPullbackFunctor φ).obj A) ⟶
      (pseudoF μG μH φ hφ).obj (heckeNondegenerateModule μG A) := by
  let ρ := A.representation
  let E := regularOfCompletion μG ρ A.isSmooth
  refine ObjectProperty.homMk
    { toFun := fun x => ⟨E x.val,
        regularOfSmoothCompletion_mem_pseudoPart μG μH φ hφ ρ A.isSmooth x⟩
      map_zero' := Subtype.ext E.map_zero
      map_add' := fun x y => Subtype.ext (E.map_add x.val y.val)
      map_smul' := ?_ }
  intro a x
  apply Subtype.ext
  let := NonUnitalModule.regular (HeckeAlgebra μG)
  let := heckeNonUnitalModule μG ρ A.isSmooth
  apply NonUnitalModuleHom.ext
  intro b
  exact regularOfCompletion_heckeAction μG μH φ hφ ρ A.isSmooth a x b

private theorem smoothCompletionToPseudo_bijective (A : SmoothRep.{0, uG, v} ℂ G) :
    Function.Bijective (smoothCompletionToPseudo μG μH φ hφ A).hom.toAddMonoidHom := by
  let ρ := A.representation
  let E := regularHomCompactCompletionEquiv μG ρ A.isSmooth
  constructor
  · intro x y h
    apply Subtype.ext
    exact E.symm.injective (congrArg Subtype.val h)
  · intro q
    have hq : E.symm (E q.val) ∈ pseudoPart μG μH φ hφ ρ A.isSmooth := by
      exact (E.symm_apply_apply q.val).symm ▸ q.property
    let x : smoothVectors (completionPullback φ ρ A.isSmooth) :=
      ⟨E q.val, smooth_of_regularOfCompletion_mem_pseudoPart μG μH φ hφ ρ A.isSmooth _ hq⟩
    exact ⟨x, Subtype.ext (E.symm_apply_apply q.val)⟩

/-- The pseudo-restriction of the integrated module is the integrated module
of the subgroup-smooth part of the compact-open completion. -/
def heckePseudoRestrictionCompactCompletionIso :
    heckeNondegenerateModuleFunctor.{uG, v} μG ⋙ pseudoF μG μH φ hφ ≅
      smoothCompletionPullbackFunctor φ ⋙ heckeNondegenerateModuleFunctor μH :=
  (NatIso.ofComponents
    (fun A => nondegenerateIsoOfBijective (smoothCompletionToPseudo μG μH φ hφ A)
      (smoothCompletionToPseudo_bijective μG μH φ hφ A)) (by
    intro A B f
    apply ObjectProperty.hom_ext
    apply NonUnitalModuleHom.ext
    intro x
    apply Subtype.ext
    let EA := regularHomCompactCompletionEquiv μG A.representation A.isSmooth
    let EB := regularHomCompactCompletionEquiv μG B.representation B.isSmooth
    let T := SmoothRep.hom f
    let := NonUnitalModule.regular (HeckeAlgebra μG)
    let := heckeNonUnitalModule μG A.representation A.isSmooth
    let := heckeNonUnitalModule μG B.representation B.isSmooth
    apply EB.injective
    change EB (EB.symm (CompactCompletion.map A.isSmooth B.isSmooth T x.val)) =
      EB ((heckeActionIntertwiner μG A.isSmooth B.isSmooth T).toNonUnitalModuleHom.comp
        (EA.symm x.val))
    rw [EB.apply_symm_apply]
    exact ((regularHomCompactCompletionEquiv_natural μG A.representation A.isSmooth B.isSmooth T
      (EA.symm x.val)).trans
      (congrArg (CompactCompletion.map A.isSmooth B.isSmooth T) (EA.apply_symm_apply x.val))).symm)).symm

/-- The actual smooth pseudo-restriction is naturally isomorphic to the
subgroup-smooth part of the compact-open completion. -/
def smoothPseudoRestrictionCompactCompletionIso
    (eH : (heckeNondegenerateModuleFunctor.{uH, max uG v} μH).IsEquivalence) :
    smoothPseudoF μG μH φ hφ eH ≅
      smoothCompletionPullbackFunctor.{uG, uH, max uG v} φ := by
  letI := eH
  exact Iso.compInverseIso (H := (heckeNondegenerateModuleFunctor μH).asEquivalence)
    (heckePseudoRestrictionCompactCompletionIso μG μH φ hφ)

end FunctorComparison

end Langlands.Hecke.Homomorphism
