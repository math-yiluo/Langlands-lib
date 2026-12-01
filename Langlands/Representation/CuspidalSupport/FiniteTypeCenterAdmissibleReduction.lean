import Langlands.Representation.CuspidalSupport.FiniteTypeCenterAdmissibleAssembly
import Langlands.Representation.CuspidalSupport.CenterFiniteHoweReduction
import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsInvariantCenterProof
import Langlands.Representation.CuspidalSupport.BernsteinBlockCenterFunctionsReduction
import Langlands.Representation.CuspidalSupport.BernsteinBlockHomEquivalenceReduction
import Langlands.Representation.CuspidalSupport.BernsteinCenterFunctionsReduction
import Langlands.Representation.CuspidalSupport.BernsteinComponentVarietyProof
import Langlands.Representation.CuspidalSupport.InducedProgeneratorEndFreeProof

/-! # Centre admissibility from Bernstein decomposition and the induced progenerators -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local instance centerAdmissibilityAmbientAffine : IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom
local instance centerAdmissibilityFieldT2 : T2Space F :=
  Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
local instance centerAdmissibilityAmbientTopology : TopologicalSpace (rationalPoints G) :=
  pointTopology
local instance centerAdmissibilityLeviClosedImmersion (J : Finset (SimpleRoot i ν)) :
    IsClosedImmersion (Standard.leviHom i ν (rootSet i ν J)).hom.hom.left :=
  Standard.isClosedSubgroup_leviHom i ν (rootSet i ν J)
local instance centerAdmissibilityLeviAffine (J : Finset (SimpleRoot i ν)) :
    IsAffine (bernsteinLeviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviHom i ν (rootSet i ν J)).hom.hom.left
local instance centerAdmissibilityLeviFiniteType (J : Finset (SimpleRoot i ν)) :
    LocallyOfFiniteType (bernsteinLeviScheme i ν J).X.hom := by
  rw [← (Standard.leviHom i ν (rootSet i ν J)).hom.hom.w]
  infer_instance
local instance centerAdmissibilityLeviTopology (J : Finset (SimpleRoot i ν)) :
    TopologicalSpace (rationalPoints (bernsteinLeviScheme i ν J)) :=
  rationalPointTopology F (bernsteinLeviScheme i ν J).X

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (family : BernsteinStandardFamily i ν)

private def HasLeviCenterExpansion
    {C E : Type*} [Category C] [Preadditive C] [Category E] [Preadditive E]
    (I : C ⥤ E) (D : C) : Prop :=
  ∃ (n : ℕ) (b : Fin n → End D),
    ∀ z : Subring.center (End D), ∃ c : Fin n → End D,
      (∀ k, End.of (I.map (c k).asHom) ∈ Subring.center (End (I.obj D))) ∧
        z.val.asHom = ∑ k, (b k).asHom ≫ (c k).asHom

private def HasInducedEndBasis
    {C E : Type*} [Category C] [Preadditive C] [Category E] [Preadditive E]
    (I : C ⥤ E) (D : C) : Prop :=
  ∃ (m : ℕ) (b : Fin m → (I.obj D ⟶ I.obj D)),
    ∀ f : I.obj D ⟶ I.obj D, ∃! c : Fin m → Subring.center (End D),
      f = ∑ k, I.map (c k).val.asHom ≫ b k

private def HasCategoryCenterExpansion {E : Type*} [Category E] [Preadditive E]
    (B : E) : Prop :=
  ∃ (n : ℕ) (b : Fin n → (B ⟶ B)), ∀ f : B ⟶ B,
    ∃ z : Fin n → CatCenter E, f = ∑ k, b k ≫ (z k).app B

private def CenterEvaluationSurjective {E : Type*} [Category E] [Preadditive E]
    (B : E) : Prop :=
  ∀ f : End B, f ∈ Subring.center (End B) → ∃ z : CatCenter E, z.app B = f.asHom

set_option maxHeartbeats 1200000 in
private theorem finite_levi_center_expansion
    (a : BernsteinCuspidalDatum.{uF, max uF uV} i ν family)
    (ρ₀ : SmoothRep.{0, uF, max uF uV} ℂ
      (rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)))
    (hρ₀ : ρ₀.IsIrreducible)
    (j : ρ₀ ⟶ SmoothRep.restrictSubgroup
      (rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)) a.representation)
    (hj : Function.Injective (SmoothRep.hom j)) :
    let D := rationalNormKernelSummandInduction (bernsteinLeviScheme i ν a.roots) ρ₀
    let I := bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family a.roots
    HasLeviCenterExpansion I D := by
  classical
  intro D I
  let M := bernsteinLeviScheme i ν a.roots
  let X := unramifiedCharacters (fun χ => (rationalNormCharacters M χ).toMul)
  let R := unramifiedRegularFunctions (fun χ => (rationalNormCharacters M χ).toMul)
  let A := Subalgebra.center ℂ (End D)
  obtain ⟨⟨W, hW, hpres, horbit⟩, -⟩ :=
    bernsteinComponentVariety.{uF, max uF uV} F G T i ν family a
  obtain ⟨Ψ, hΨinj, hΨrange, hΨeval⟩ :=
    bernsteinLeviCenterVarietyStatement_holds.{uF, uV} F G T i ν family a ρ₀ hρ₀ j hj
  let O := InvariantFunctions.fixedSubalgebra R W
  have hreg (z : A) : Ψ z ∈ R := by
    have h : Ψ z ∈ Set.range Ψ := Set.mem_range_self z
    rw [hΨrange] at h
    exact h.1
  let ψ : A →ₐ[ℂ] R := Ψ.codRestrict R hreg
  have hψinj : Function.Injective ψ := fun _ _ h => hΨinj (congrArg Subtype.val h)
  have hO : O ≤ ψ.range := by
    intro f hf
    have h : (f : X → ℂ) ∈ Set.range Ψ := by
      rw [hΨrange]
      refine ⟨f.property, fun s hs χ => ?_⟩
      obtain ⟨w, hw, he⟩ := (horbit (χ * s) χ).mp
        (twist_mul_stabilizer_associated.{uF, uV} i ν family a s χ hs)
      rw [← he]
      exact hf w hw χ
    obtain ⟨z, hz⟩ := h
    exact ψ.mem_range.mpr ⟨z, Subtype.ext hz⟩
  let e := AlgEquiv.ofInjective ψ hψinj
  let α : O →ₐ[ℂ] A := e.symm.toAlgHom.comp (Subalgebra.inclusion hO)
  have hα (f : O) : ψ (α f) = (f : R) :=
    congrArg Subtype.val (e.apply_symm_apply (Subalgebra.inclusion hO f))
  have hinv (f : O) :
      End.of (I.map (α f).val.asHom) ∈ Subring.center (End (I.obj D)) := by
    have hρ₀nontrivial : Nontrivial ρ₀ :=
      Langlands.Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hρ₀
    apply bernsteinInvariantCenterInclusion.{uF, uV} F G T i ν family a ρ₀ hρ₀ j hj
      (α f).val ((Subring.mem_center_iff).mpr (Subalgebra.mem_center_iff.mp (α f).property))
    intro ω ω' hAssoc c hc φ'
    obtain ⟨φ, hφ⟩ :=
      bernsteinCuspidalDatum_exists_surjective_twist.{uF, uV} i ν family a ρ₀ j hj ω
    let twist := rationalUnramifiedTwist M ω a.representation
    have : Nontrivial twist :=
      Langlands.Classification.SegmentHeadSupport.nontrivial_of_isIrreducible
        ((isIrreducible_rationalUnramifiedTwist_iff M ω a.representation).mpr a.irreducible)
    have hcΨ : c = Ψ (α f) ω :=
      smul_eq_of_surjective φ hφ ((hc φ).symm.trans (hΨeval (α f) ω φ))
    have hvalues : Ψ (α f) ω = Ψ (α f) ω' := by
      have hfun : Ψ (α f) = ((f : R) : X → ℂ) :=
        congrArg (fun r : R => (r : X → ℂ)) (hα f)
      obtain ⟨w, hw, he⟩ := (horbit ω ω').mp hAssoc
      rw [hfun, ← he]
      exact f.property w hw ω'
    rw [hcΨ, hvalues]
    exact hΨeval (α f) ω' φ'
  have : Finite W := hW
  have hM := (bernsteinStandardRepresentativesGeometric i ν family a.roots).2.1.isConnectedReductive
  have : Algebra.FiniteType ℂ R := rationalUnramifiedRegularFunctions_finiteType M
    (continuous_rationalValuationImageProjection M) hM
  have : Algebra.FiniteType ℂ O := InvariantFunctions.fixedSubalgebra_finiteType hpres
  have : IsNoetherianRing O := Algebra.FiniteType.isNoetherianRing ℂ O
  have : Algebra.IsIntegral O R := InvariantFunctions.fixedSubalgebra_isIntegral hpres
  have : Algebra.FiniteType O R := Algebra.FiniteType.of_restrictScalars_finiteType ℂ O R
  have hfin := Algebra.IsIntegral.finite (R := O) (A := R)
  have : Module.Finite O R := hfin
  have : IsNoetherian O R := isNoetherian_of_isNoetherianRing_of_finite O R
  let : Module O A := Module.compHom A α.toRingHom
  let lift : A →ₗ[O] R :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun f z => by
        change ψ (α f * z) = (f : R) * ψ z
        rw [map_mul, hα] }
  have : Module.Finite O A := Module.Finite.of_injective lift hψinj
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := O) (M := A)
  refine ⟨n, fun k => (b k).val, fun z => ?_⟩
  let z' : A := ⟨z.val, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp z.property)⟩
  have hz' : z' ∈ Submodule.span O (Set.range b) := hb ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hz'
  refine ⟨fun k => (α (c k)).val, fun k => hinv (c k), ?_⟩
  let ev : A →+ (D ⟶ D) := End.addEquiv.toAddMonoidHom.comp (Subalgebra.val A).toAddMonoidHom
  have h := congrArg ev hc.symm
  rw [map_sum] at h
  exact h

private theorem exists_extend_block_center
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] {S : Type*}
    {P : S → ObjectProperty (SmoothRep.{0, _, uV} ℂ G₀)}
    (hD : Renard.IsCategoryDecomposition P) (s : S)
    (z : CatCenter (P s).FullSubcategory) :
    ∃ Z : CatCenter (SmoothRep.{0, _, uV} ℂ G₀),
      ∀ X (hX : P s X), Z.app X = (z.app ⟨X, hX⟩).hom := by
  classical
  let w (t : S) (X : SmoothRep.{0, _, uV} ℂ G₀) (hX : P t X) : X ⟶ X :=
    if h : t = s then (z.app ⟨X, h ▸ hX⟩).hom else 0
  have hw (t : S) (X Y : SmoothRep.{0, _, uV} ℂ G₀) (hX : P t X) (hY : P t Y)
      (f : X ⟶ Y) : f ≫ w t Y hY = w t X hX ≫ f := by
    by_cases h : t = s
    · subst t
      simpa only [w, dite_eq_left rfl, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.homMk_hom] using congrArg (fun g => g.hom)
          (z.naturality (ObjectProperty.homMk f : (⟨X, hX⟩ : (P s).FullSubcategory) ⟶ ⟨Y, hY⟩))
    · simp only [w, dite_eq_right h, comp_zero, zero_comp]
  refine ⟨SmoothRep.assembledCenter hD w hw, fun X hX => ?_⟩
  simpa only [w, dite_eq_left rfl] using SmoothRep.assembledCenter_app_of_mem hD w hw s X hX

private theorem centerEvaluationSurjective_of_block_equivalence
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] {S : Type*}
    {P : S → ObjectProperty (SmoothRep.{0, _, uV} ℂ G₀)}
    (hD : Renard.IsCategoryDecomposition P) (s : S) {B : SmoothRep.{0, _, uV} ℂ G₀}
    (hB : P s B)
    (hEq : (preadditiveCoyonedaObj (⟨B, hB⟩ : (P s).FullSubcategory)).IsEquivalence) :
    CenterEvaluationSurjective B := by
  intro f hf
  let B' : (P s).FullSubcategory := ⟨B, hB⟩
  have hEq' : (preadditiveCoyonedaObj B').IsEquivalence := hEq
  let f' : End B' := End.of (ObjectProperty.homMk f.asHom)
  have hf' : f' ∈ Subring.center (End B') := by
    apply Subring.mem_center_iff.mpr
    intro g
    apply End.ext
    apply ObjectProperty.hom_ext
    exact congrArg End.asHom ((Subring.mem_center_iff.mp hf) (End.of g.asHom.hom))
  obtain ⟨z, hz⟩ := Renard.generatorCenterEvaluation_surjective B' ⟨f', hf'⟩
  obtain ⟨Z, hZ⟩ := exists_extend_block_center hD s z
  exact ⟨Z, (hZ B hB).trans (congrArg (fun t => t.val.asHom.hom) hz)⟩

private theorem finite_center_expansion_of_induction
    {C E : Type*} [Category C] [Preadditive C] [Category E] [Preadditive E]
    (I : C ⥤ E) [I.Additive] {D : C} {B : E} (e : I.obj D ≅ B)
    (hBasis : HasInducedEndBasis I D) (hLevi : HasLeviCenterExpansion I D)
    (hZ : CenterEvaluationSurjective B) :
    HasCategoryCenterExpansion B := by
  classical
  obtain ⟨m, b, hb⟩ := hBasis
  obtain ⟨n, d, hd⟩ := hLevi
  let index : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let g (k : Fin m × Fin n) : B ⟶ B := e.inv ≫ I.map (d k.2).asHom ≫ b k.1 ≫ e.hom
  refine ⟨m * n, fun k => g (index.symm k), fun f => ?_⟩
  obtain ⟨c, hc, -⟩ := hb (e.hom ≫ f ≫ e.inv)
  choose α hα hsum using fun k => hd (c k)
  let coeff (k : Fin m × Fin n) : End B :=
    End.of (e.inv ≫ I.map (α k.1 k.2).asHom ≫ e.hom)
  have hcoeff (k : Fin m × Fin n) : coeff k ∈ Subring.center (End B) := by
    apply Subring.mem_center_iff.mpr
    intro q
    apply End.ext
    have h := (Subring.mem_center_iff.mp (hα k.1 k.2))
      (End.of (e.hom ≫ q.asHom ≫ e.inv))
    exact conj_comm_of_comm e _ _ (congrArg End.asHom h).symm
  choose z hz using fun k => hZ (coeff k) (hcoeff k)
  refine ⟨fun k => z (index.symm k), ?_⟩
  change f = ∑ k, (fun k => g k ≫ (z k).app B) (index.symm k)
  rw [index.symm.sum_comp (fun k => g k ≫ (z k).app B), Fintype.sum_prod_type]
  have hconj := congrArg (fun a : I.obj D ⟶ I.obj D => e.inv ≫ a ≫ e.hom) hc
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Preadditive.comp_sum, Preadditive.sum_comp] at hconj
  refine hconj.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [hsum k, I.map_sum]
  simp only [I.map_comp, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  apply Finset.sum_congr rfl
  intro l _
  have hcomm : I.map (α k l).asHom ≫ b k = b k ≫ I.map (α k l).asHom :=
    congrArg End.asHom ((Subring.mem_center_iff.mp (hα k l)) (End.of (b k)))
  rw [hz (k, l)]
  dsimp only [coeff]
  simp only [g, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (I.map (α k l).asHom) (b k), hcomm, Category.assoc]

private theorem represented_induced_end_basis
    {k : Type uF} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G₀ : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G₀) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G₀) := pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G₀)] [NonarchimedeanGroup (rationalPoints G₀)]
      (P M N : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G₀) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r)),
      haveI := hl.isConnectedReductive.isAffineHom
      haveI : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
      haveI := hl.isConnectedReductive.smooth
      letI : TopologicalSpace (rationalPoints M) := RepresentedParabolic.leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) :=
        RepresentedParabolic.leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) :=
        RepresentedParabolic.leviPoints_nonarchimedeanGroup p l hp hl
      ∀ (π : SmoothRep.{0, uF, uV} ℂ (rationalPoints M)), π.IsIrreducible →
        RepresentedParabolic.IsSupercuspidal π →
      ∀ (ρ₀ : SmoothRep.{0, uF, uV} ℂ (rationalCommonNormKernel M)), ρ₀.IsIrreducible →
      ∀ (j : ρ₀ ⟶ SmoothRep.restrictSubgroup (rationalCommonNormKernel M) π),
        Function.Injective (SmoothRep.hom j) →
        let D := rationalNormKernelSummandInduction M ρ₀
        let I := RepresentedParabolic.leviInductionFunctor p l r hp hr hl hmul
        HasInducedEndBasis I D := by
  intro _ _ P M N p l r hp hl hr hmul π hπ hsc ρ₀ hρ₀ j hj
  exact (RepresentedParabolic.inducedProgeneratorEndFree.{uF, uV} k G₀ hG P M N p l r
    hp hl hr hmul π hπ hsc ρ₀ hρ₀ j hj).2.2.2

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1200000 in
private theorem exists_induced_end_basis
    (a : BernsteinCuspidalDatum.{uF, max uF uV} i ν family)
    (ρ₀ : SmoothRep.{0, uF, max uF uV} ℂ
      (rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)))
    (hρ₀ : ρ₀.IsIrreducible)
    (j : ρ₀ ⟶ SmoothRep.restrictSubgroup
      (rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)) a.representation)
    (hj : Function.Injective (SmoothRep.hom j)) :
    let D := rationalNormKernelSummandInduction (bernsteinLeviScheme i ν a.roots) ρ₀
    let I := bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family a.roots
    HasInducedEndBasis I D := by
  intro D I
  let A := bernsteinStandardRepresentativesGeometric i ν family a.roots
  let p := Standard.parabolicHom i ν (rootSet i ν a.roots)
  let l := Standard.leviToParabolic i ν (rootSet i ν a.roots)
  let r := Standard.unipotentToParabolic i ν (rootSet i ν a.roots)
  exact represented_induced_end_basis.{uF, max uF uV} G family.connectedReductive
    (Standard.parabolicScheme i ν (rootSet i ν a.roots)) (bernsteinLeviScheme i ν a.roots)
    (Standard.unipotentScheme i ν (rootSet i ν a.roots))
    p l r A.1 A.2.1 A.2.2.1 A.2.2.2 a.representation a.irreducible
    (a.isSupercuspidal i ν family) ρ₀ hρ₀ j hj

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1200000 in
private theorem finite_induced_center_expansion
    (hD : Renard.IsCategoryDecomposition
      (bernsteinSaturatedBlockProperty.{uF, uV} i ν family))
    (a : BernsteinCuspidalDatum.{uF, max uF uV} i ν family)
    (ρ₀ : SmoothRep.{0, uF, max uF uV} ℂ
      (rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)))
    (hρ₀ : ρ₀.IsIrreducible)
    (j : ρ₀ ⟶ SmoothRep.restrictSubgroup
      (rationalCommonNormKernel (bernsteinLeviScheme i ν a.roots)) a.representation)
    (hj : Function.Injective (SmoothRep.hom j)) :
    let D := rationalNormKernelSummandInduction (bernsteinLeviScheme i ν a.roots) ρ₀
    let B := (normalizedInductionFunctor (family.decomposition a.roots)
      (family.closedUnipotent a.roots)).obj (bernsteinLiteralLeviRep i ν a.roots D)
    ∀ (hB : bernsteinSaturatedBlockProperty i ν family (bernsteinInertialClass i ν family a) B),
      (preadditiveCoyonedaObj (⟨B, hB⟩ :
        BernsteinSaturatedBlock i ν family (bernsteinInertialClass i ν family a))).IsEquivalence →
      HasCategoryCenterExpansion B := by
  classical
  intro D B hB hEq
  let s := bernsteinInertialClass i ν family a
  let I := bernsteinStandardRepresentedInductionFunctor.{uF, uV} i ν family a.roots
  let e : I.obj D ≅ B := bernsteinStandardRepresentedInductionIso.{uF, uV} i ν family a.roots D
  let A := bernsteinStandardRepresentativesGeometric i ν family a.roots
  let p := Standard.parabolicHom i ν (rootSet i ν a.roots)
  let l := Standard.leviToParabolic i ν (rootSet i ν a.roots)
  let r := Standard.unipotentToParabolic i ν (rootSet i ν a.roots)
  have : I.Additive :=
    RepresentedParabolic.leviInductionFunctor_additive.{uF, max uF uV}
      p l r A.1 A.2.2.1 A.2.1 A.2.2.2
  refine finite_center_expansion_of_induction I e
    (exists_induced_end_basis.{uF, uV} i ν family a ρ₀ hρ₀ j hj)
    (finite_levi_center_expansion.{uF, uV} i ν family a ρ₀ hρ₀ j hj)
    (centerEvaluationSurjective_of_block_equivalence hD s hB hEq)

include family in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
private theorem isCenterAdmissible_of_inputs
    (hDecomp : BernsteinDecompositionStatement.{uF, max uF uV})
    (hProg : BernsteinInducedProgeneratorStatement.{uF, uV})
    (τ : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G))
    (hfinite : Module.Finite (MonoidAlgebra ℂ (rationalPoints G)) τ.representation.asModule) :
    τ.IsCenterAdmissible := by
  classical
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let P := bernsteinSaturatedBlockProperty.{uF, uV} i ν family
  have hP : bernsteinBlockProperty.{uF, max uF uV} i ν family = P :=
    funext fun s => funext fun X => propext (bernsteinBlockProperty_iff_saturated s X)
  have hD : Renard.IsCategoryDecomposition P := hP ▸ hDecomp F G T i ν family
  have generators (s : BernsteinInertialClass.{uF, max uF uV} i ν family) :
      ∃ B : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G), P s B ∧
        (∀ (X Y : SmoothRep.{0, uF, max uF uV} ℂ (rationalPoints G)), P s X → P s Y →
          ∀ f g : X ⟶ Y, f ≠ g → ∃ h : B ⟶ X, h ≫ f ≠ h ≫ g) ∧
        HasCategoryCenterExpansion B := by
    obtain ⟨a, rfl⟩ := exists_bernsteinInertialClass_eq i ν family s
    obtain ⟨ρ₀, j, hρ₀, hj⟩ := bernsteinCuspidalDatum_exists_normKernelConstituent.{uF, uV}
      i ν family a
    let D := rationalNormKernelSummandInduction (bernsteinLeviScheme i ν a.roots) ρ₀
    let B := (normalizedInductionFunctor (family.decomposition a.roots)
      (family.closedUnipotent a.roots)).obj (bernsteinLiteralLeviRep i ν a.roots D)
    obtain ⟨hB, hproj, hfin, hsep⟩ := hProg F G T i ν family a ρ₀ hρ₀ j hj
    have hEq := bernsteinSaturatedBlock_homEquivalence_of_finite_projective_generator i ν family
      (bernsteinInertialClass i ν family a) ⟨B, hB⟩ hproj hfin hsep
    refine ⟨B, hB, ?_, finite_induced_center_expansion.{uF, uV} i ν family hD
      a ρ₀ hρ₀ j hj hB hEq⟩
    intro X Y hX hY f g hne
    obtain ⟨h, hh⟩ := hsep ⟨X, hX⟩ ⟨Y, hY⟩ (ObjectProperty.homMk f) (ObjectProperty.homMk g)
      (fun heq => hne (congrArg (fun q => q.hom) heq))
    exact ⟨h.hom, fun heq => hh (ObjectProperty.hom_ext _ heq)⟩
  choose B hB hsep hEnd using generators
  exact SmoothRep.isCenterAdmissible_of_finiteType_of_block_generators.{uF, uV}
    hD B hB (fun s {X Y} => hsep s X Y) hEnd τ hfinite

/-- The VI.10.7 Theorem from Bernstein decomposition and the induced progenerators. -/
theorem finiteTypeCenterAdmissible_of_inputs
    (hDecomp : BernsteinDecompositionStatement.{uF, max uF uV})
    (hProg : BernsteinInducedProgeneratorStatement.{uF, uV}) :
    RepresentedParabolic.FiniteTypeCenterAdmissibleStatement.{uF, uV} := by
  intro F _ _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := pointTopology
  intro _ _ A hA K hK
  have : LocallyOfFiniteType G.X.hom := by
    have := hG.smooth
    infer_instance
  obtain ⟨T, i, ν, hi, hν⟩ := exists_maximalSplitTorus_genericCocharacter hG
  let family := Jacquet.standardBernsteinFamily i ν hG hi hν
  let L := SmoothRep.universeLift.{uF} A
  have hL : Module.Finite (MonoidAlgebra ℂ (rationalPoints G)) L.representation.asModule :=
    (SmoothRep.moduleFinite_universeLift_iff A).mpr hA
  obtain ⟨n, s, hs, hspan⟩ := isCenterAdmissible_of_inputs i ν family hDecomp hProg L hL K hK
  refine ⟨n, fun k => (s k).down, fun k g hg => congrArg ULift.down (hs k g hg), ?_⟩
  intro x hx
  obtain ⟨z, hz⟩ := hspan (ULift.up x) (fun g hg => congrArg ULift.up (hx g hg))
  refine ⟨fun k => SmoothRep.catCenterUniverseRestrict (rationalPoints G) (z k), ?_⟩
  let down : L →ₗ[ℂ] A := (SmoothRep.universeLiftEquiv.{uF} A).symm.toLinearMap
  have h := congrArg down hz
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [SmoothRep.hom_app_universeLift]
  rfl

end Langlands.CuspidalSupport
