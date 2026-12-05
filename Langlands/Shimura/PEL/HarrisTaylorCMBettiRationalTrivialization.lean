import Langlands.Shimura.PEL.HarrisTaylorCMBettiRationalEvaluation
import Langlands.Shimura.PEL.HarrisTaylorCMBettiSheafSections
import Langlands.Topology.ConstantModuleSheaf
import Langlands.Topology.LocallyConstant.SubOpenImage
import Mathlib.Topology.Sheaves.Functors

/-! # Local trivialization of the rational Harris Betti sheaf -/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients
open Langlands.Topology

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Points" => (C.Domain × Gf)
local notation "Sh" => cmHarrisComplexPoints D C U
local notation "q" => cmHarrisComplexProjection D C U
local notation "Q(" O ")" => q ⁻¹' ((O : Opens Sh) : Set Sh)
local notation "Kf" => CompactOpenLevel.inverseOpposite U.obj
local notation "diag" => D.rationalInvolution.finiteAdelicDiagonal
local notation "B(" O ")" => cmHarrisLocalSections D C ρ U ((O : Opens Sh) : Set Sh)
local notation "ev(" O "," x ")" => cmHarrisRationalBettiEvaluation D C ρ U O x
local notation "inc(" h ")" => Set.inclusion (Set.preimage_mono (f := q) h)

private abbrev projectionOnOpen (V : Opens Sh) : Q(V) → V := (V : Set Sh).restrictPreimage q

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem isQuotientMap_projectionOnOpen (V : Opens Sh) :
    IsQuotientMap (projectionOnOpen D C U V) :=
  (isQuotientMap_cmHarrisComplexProjection D C U).restrictPreimage_isOpen V.isOpen

/-- Evaluation at a lift, packaged as a linear equivalence from its bijectivity. -/
private def evalEquiv (O : Opens Sh) (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x)))
    (x : Q(O)) : B(O) ≃ₗ[K] W :=
  LinearEquiv.ofBijective (ev(O,x)) (hEval x)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem evalEquiv_apply (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) (x : Q(O)) (s : B(O)) :
    evalEquiv D C ρ U O hEval x s = s.val x := rfl

private def sectionOverLift (O : Opens Sh) (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x)))
    (V : Opens Sh) (hV : V ≤ O) (t : B(V)) (x : Q(V)) : B(O) :=
  (evalEquiv D C ρ U O hEval (inc(hV) x)).symm (t.val x)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem sectionOverLift_apply (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) (V : Opens Sh) (hV : V ≤ O)
    (t : B(V)) (x : Q(V)) :
    (sectionOverLift D C ρ U O hEval V hV t x).val (inc(hV) x) = t.val x :=
  (evalEquiv D C ρ U O hEval (inc(hV) x)).apply_symm_apply _

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem sectionOverLift_factors (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) (V : Opens Sh) (hV : V ≤ O)
    (t : B(V)) :
    Function.FactorsThrough (sectionOverLift D C ρ U O hEval V hV t)
      (projectionOnOpen D C U V) := by
  intro x y he
  obtain ⟨γ, k, hk, h₁, h₂⟩ := (LevelSpace.mk_eq_mk (ι := diag) (Kf).subgroup x.val y.val).mp
    (congrArg Subtype.val he)
  apply (evalEquiv D C ρ U O hEval (inc(hV) y)).injective
  rw [evalEquiv_apply, evalEquiv_apply,
    (sectionOverLift D C ρ U O hEval V hV t x).property.2 (inc(hV) x) (inc(hV) y) γ k hk h₁ h₂,
    sectionOverLift_apply, sectionOverLift_apply, t.property.2 x y γ k hk h₁ h₂]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem isLocallyConstant_sectionOverLift (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) (V : Opens Sh) (hV : V ≤ O)
    (t : B(V)) :
    IsLocallyConstant (sectionOverLift D C ρ U O hEval V hV t) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  let w := sectionOverLift D C ρ U O hEval V hV t x
  obtain ⟨N, hN, hxN, ht⟩ := t.property.1.exists_open x
  obtain ⟨M, hM, hxM, hw⟩ := (w.property.1.comp_continuous (continuous_inclusion
    (Set.preimage_mono (f := q) hV))).exists_open x
  refine ⟨N ∩ M, hN.inter hM, ⟨hxN, hxM⟩, ?_⟩
  intro y hy
  apply (evalEquiv D C ρ U O hEval (inc(hV) y)).injective
  rw [evalEquiv_apply, evalEquiv_apply, sectionOverLift_apply, ht y hy.1]
  exact (sectionOverLift_apply D C ρ U O hEval V hV t x).symm.trans (hw y hy.2).symm

private def parameterFunction (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) (V : Opens Sh) (hV : V ≤ O)
    (t : B(V)) : LocallyConstant V (B(O)) :=
  LocallyConstantQuotient.descend (projectionOnOpen D C U V)
    (isQuotientMap_projectionOnOpen D C U V)
    ⟨sectionOverLift D C ρ U O hEval V hV t,
      isLocallyConstant_sectionOverLift D C ρ U O hEval V hV t⟩
    (sectionOverLift_factors D C ρ U O hEval V hV t)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem parameterFunction_apply (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) (V : Opens Sh) (hV : V ≤ O)
    (t : B(V)) (x : Q(V)) :
    (parameterFunction D C ρ U O hEval V hV t (projectionOnOpen D C U V x)).val (inc(hV) x) =
      t.val x := by
  rw [parameterFunction, LocallyConstantQuotient.descend_apply]
  exact sectionOverLift_apply D C ρ U O hEval V hV t x

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem parameterFunction_ext (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) (V : Opens Sh) (hV : V ≤ O)
    {g g' : LocallyConstant V (B(O))}
    (h : ∀ x : Q(V), (g (projectionOnOpen D C U V x)).val (inc(hV) x) =
      (g' (projectionOnOpen D C U V x)).val (inc(hV) x)) : g = g' := by
  apply LocallyConstant.ext
  intro y
  obtain ⟨x, rfl⟩ := (isQuotientMap_projectionOnOpen D C U V).surjective y
  apply (evalEquiv D C ρ U O hEval (inc(hV) x)).injective
  rw [evalEquiv_apply, evalEquiv_apply]
  exact h x

/-- If evaluation on the larger open `O` is bijective at every lift, a section on a
subopen `V ≤ O` is a locally constant family, indexed by `V`, of sections on `O`. -/
def cmHarrisRationalBettiSectionTrivialization (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) (V : Opens Sh) (hV : V ≤ O) :
    B(V) ≃ₗ[K] LocallyConstant V (B(O)) := by
  let qh := isQuotientMap_projectionOnOpen D C U V
  let L : B(V) →ₗ[K] LocallyConstant V (B(O)) :=
    { toFun := parameterFunction D C ρ U O hEval V hV
      map_add' := by
        intro t t'
        apply parameterFunction_ext D C ρ U O hEval V hV
        intro x
        change (parameterFunction D C ρ U O hEval V hV (t + t')
            (projectionOnOpen D C U V x)).val (inc(hV) x) =
          (parameterFunction D C ρ U O hEval V hV t (projectionOnOpen D C U V x)).val
              (inc(hV) x) +
            (parameterFunction D C ρ U O hEval V hV t' (projectionOnOpen D C U V x)).val
              (inc(hV) x)
        rw [parameterFunction_apply, parameterFunction_apply, parameterFunction_apply]
        rfl
      map_smul' := by
        intro r t
        apply parameterFunction_ext D C ρ U O hEval V hV
        intro x
        change (parameterFunction D C ρ U O hEval V hV (r • t)
            (projectionOnOpen D C U V x)).val (inc(hV) x) =
          r • (parameterFunction D C ρ U O hEval V hV t (projectionOnOpen D C U V x)).val
            (inc(hV) x)
        rw [parameterFunction_apply, parameterFunction_apply]
        rfl }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro t t' he
    apply Subtype.ext
    funext x
    calc
      t.val x = (L t (projectionOnOpen D C U V x)).val (inc(hV) x) :=
        (parameterFunction_apply D C ρ U O hEval V hV t x).symm
      _ = (L t' (projectionOnOpen D C U V x)).val (inc(hV) x) := by rw [he]
      _ = t'.val x := parameterFunction_apply D C ρ U O hEval V hV t' x
  · intro g
    let f (x : Q(V)) : W := (g (projectionOnOpen D C U V x)).val (inc(hV) x)
    have hf : IsLocallyConstant f := by
      apply (IsLocallyConstant.iff_exists_open _).2
      intro x
      obtain ⟨N, hN, hxN, hg⟩ :=
        (g.isLocallyConstant.comp_continuous qh.continuous).exists_open x
      obtain ⟨M, hM, hxM, ht⟩ := ((g (projectionOnOpen D C U V x)).property.1.comp_continuous
        (continuous_inclusion (Set.preimage_mono (f := q) hV))).exists_open x
      refine ⟨N ∩ M, hN.inter hM, ⟨hxN, hxM⟩, ?_⟩
      intro y hy
      change (g (projectionOnOpen D C U V y)).val (inc(hV) y) =
        (g (projectionOnOpen D C U V x)).val (inc(hV) x)
      have hgy : g (projectionOnOpen D C U V y) = g (projectionOnOpen D C U V x) := hg y hy.1
      rw [hgy]
      exact ht y hy.2
    let t : B(V) := ⟨f, hf, by
      intro x y γ k hk h₁ h₂
      have he : projectionOnOpen D C U V x = projectionOnOpen D C U V y :=
        Subtype.ext ((LevelSpace.mk_eq_mk (ι := diag) (Kf).subgroup x.val y.val).mpr
          ⟨γ, k, hk, h₁, h₂⟩)
      change (g (projectionOnOpen D C U V y)).val (inc(hV) y) =
        cmHarrisRationalAction D ρ γ ((g (projectionOnOpen D C U V x)).val (inc(hV) x))
      rw [← he]
      exact (g (projectionOnOpen D C U V x)).property.2 (inc(hV) x) (inc(hV) y) γ k hk h₁ h₂⟩
    refine ⟨t, parameterFunction_ext D C ρ U O hEval V hV fun x => ?_⟩
    exact parameterFunction_apply D C ρ U O hEval V hV t x

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
@[simp] theorem cmHarrisRationalBettiSectionTrivialization_apply (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) (V : Opens Sh) (hV : V ≤ O)
    (t : B(V)) (x : Q(V)) :
    (cmHarrisRationalBettiSectionTrivialization D C ρ U O hEval V hV t
      (projectionOnOpen D C U V x)).val (inc(hV) x) = t.val x :=
  parameterFunction_apply D C ρ U O hEval V hV t x

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The locally constant parameter of a section restricts along inclusions of subopens. -/
theorem cmHarrisRationalBettiSectionTrivialization_restrict (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) {V V' : Opens Sh} (hV : V ≤ O)
    (b : V' ⟶ V) (t : B(V)) (y : V') :
    cmHarrisRationalBettiSectionTrivialization D C ρ U O hEval V' (b.le.trans hV)
        (cmHarrisLocalSectionsRestrict D C ρ U b.le t) y =
      cmHarrisRationalBettiSectionTrivialization D C ρ U O hEval V hV t
        ((Opens.toTopCat Sh).map b y) := by
  obtain ⟨x, rfl⟩ := (isQuotientMap_projectionOnOpen D C U V').surjective y
  let x' : Q(V) := Set.inclusion (Set.preimage_mono (f := q) b.le) x
  apply (evalEquiv D C ρ U O hEval (inc(b.le.trans hV) x)).injective
  rw [evalEquiv_apply, evalEquiv_apply, cmHarrisRationalBettiSectionTrivialization_apply]
  have hy : (Opens.toTopCat Sh).map b (projectionOnOpen D C U V' x) =
      projectionOnOpen D C U V x' := rfl
  have hx : (inc(b.le.trans hV) x) = inc(hV) x' := rfl
  rw [hy, hx, cmHarrisRationalBettiSectionTrivialization_apply]
  rfl

/-- Bijective evaluation at every lift to an open `O` trivializes the rational Betti sheaf
on `O`, with the space of sections on `O` as coefficient module. -/
def cmHarrisBettiSheafRestrictionConstantIso (O : Opens Sh)
    (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x))) :
    (O.isOpenEmbedding.sheafPullback (ModuleCat.{0} K)).obj (cmHarrisLocalSystem D C ρ U) ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of O)) (ModuleCat.{0} K)).obj
        (ModuleCat.of K (B(O))) := by
  let k := O.isOpenEmbedding.functor
  let η := cmHarrisLocalSystemPresheafIso D C ρ U
  let M := ModuleCat.of K (B(O))
  let E := TopCat.constantModuleSheafIso (TopCat.of O) K M
  refine (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of O))
    (ModuleCat.{0} K)).preimageIso ?_ ≪≫ E.symm
  refine NatIso.ofComponents (fun V => η.app (op (k.obj V.unop)) ≪≫
    (cmHarrisRationalBettiSectionTrivialization D C ρ U O hEval (k.obj V.unop)
      (subOpenImage_le O V.unop)).toModuleIso ≪≫
    (subOpenLocallyConstantEquiv O V.unop K (B(O))).toModuleIso) ?_
  intro V' V f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply LocallyConstant.ext
  intro y
  let b := k.map f.unop
  let w := η.hom.app (op (k.obj V'.unop)) t
  have hnat : η.hom.app (op (k.obj V.unop)) ((cmHarrisLocalSystem D C ρ U).obj.map b.op t) =
      cmHarrisLocalSectionsRestrict D C ρ U b.le w :=
    NatTrans.naturality_apply η.hom b.op t
  change cmHarrisRationalBettiSectionTrivialization D C ρ U O hEval (k.obj V.unop)
      (subOpenImage_le O V.unop)
      (η.hom.app (op (k.obj V.unop)) ((cmHarrisLocalSystem D C ρ U).obj.map b.op t))
      (subOpenImageHomeomorph O V.unop y) =
    cmHarrisRationalBettiSectionTrivialization D C ρ U O hEval (k.obj V'.unop)
      (subOpenImage_le O V'.unop) w
      (subOpenImageHomeomorph O V'.unop ((Opens.toTopCat (TopCat.of O)).map f.unop y))
  rw [hnat]
  refine (cmHarrisRationalBettiSectionTrivialization_restrict D C ρ U O hEval
    (subOpenImage_le O V'.unop) b w (subOpenImageHomeomorph O V.unop y)).trans ?_
  congr 1

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
