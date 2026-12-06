import Langlands.Shimura.PEL.HarrisTaylorCMBettiCompletedSheaf
import Langlands.Shimura.PEL.HarrisTaylorCMBettiRationalTrivialization

/-! # Local trivialization of the completed Betti sheaf -/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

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
  (p : Langlands.Global.FinitePlace ℚ) (U : SmallCMLevel D)
  (l : FinitePlacesAbove K p)

set_option hygiene false in
local notation "S" => FiniteCompletion K l.1
set_option hygiene false in
local notation "Sh" => cmHarrisComplexPoints D C U
set_option hygiene false in
local notation "q" => cmHarrisComplexProjection D C U
set_option hygiene false in
local notation "Q(" O ")" => q ⁻¹' ((O : Opens Sh) : Set Sh)
set_option hygiene false in
local notation "sections(" O ")" => cmHarrisCompletedBettiLocalSections D C ρ p U l O
set_option hygiene false in
local notation "inc(" h ")" => Set.inclusion (Set.preimage_mono (f := q) h)
set_option hygiene false in
local notation "Kf" => CompactOpenLevel.inverseOpposite U.obj
set_option hygiene false in
local notation "diag" => D.rationalInvolution.finiteAdelicDiagonal

private abbrev projectionOnOpen (V : Opens Sh) : Q(V) → V := (V : Set Sh).restrictPreimage q

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem isQuotientMap_projectionOnOpen (V : Opens Sh) :
    IsQuotientMap (projectionOnOpen D C U V) :=
  (isQuotientMap_cmHarrisComplexProjection D C U).restrictPreimage_isOpen V.isOpen

/-- Evaluation of a completed section at a lift in the Betti frame. -/
def cmHarrisCompletedBettiEvaluation (O : Opens Sh) (x : Q(O)) :
    sections(O) →ₗ[S] S ⊗[K] W :=
  (LinearMap.proj x).comp (Submodule.subtype _)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- On a preconnected open with bijective rational evaluation, completed evaluation
is bijective at the same lift. -/
theorem cmHarrisCompletedBettiEvaluation_bijective (O : Opens Sh) [PreconnectedSpace O]
    (x : Q(O)) (h : Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U O x)) :
    Function.Bijective (cmHarrisCompletedBettiEvaluation D C ρ p U l O x) := by
  let e := (LinearEquiv.ofBijective (cmHarrisRationalBettiEvaluation D C ρ U O x) h).baseChange
    K S (cmHarrisLocalSections D C ρ U (O : Set Sh)) W
  let ev := cmHarrisCompletedBettiEvaluation D C ρ p U l O x
  let a := cmHarrisRationalBettiCompletedMap D C ρ p U l O
  have he : ev.comp a = e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r t
    change r • ((1 : S) ⊗ₜ[K] t.val x) = e (r ⊗ₜ[K] t)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearEquiv.baseChange_tmul]
    rfl
  refine ⟨cmHarrisCompletedBettiEvaluation_injective D C ρ p U l O x, ?_⟩
  intro v
  obtain ⟨t, ht⟩ := e.surjective v
  exact ⟨a t, (congrArg (fun m => m t) he).trans ht⟩

set_option hygiene false in
local notation "ev(" O "," x ")" => cmHarrisCompletedBettiEvaluation D C ρ p U l O x

variable (O : Opens Sh)
  (hEval : ∀ x : Q(O), Function.Bijective (ev(O,x)))

private def assembleSection (V : Opens Sh) (hV : V ≤ O) :
    LocallyConstant V sections(O) →ₗ[S] sections(V) where
  toFun g :=
    let f (x : Q(V)) := (g (projectionOnOpen D C U V x)).val (inc(hV) x)
    ⟨f, by
      apply (IsLocallyConstant.iff_exists_open _).2
      intro x
      obtain ⟨N, hN, hxN, hg⟩ :=
        (g.isLocallyConstant.comp_continuous (isQuotientMap_projectionOnOpen D C U V).continuous).exists_open x
      obtain ⟨M, hM, hxM, ht⟩ := ((g (projectionOnOpen D C U V x)).property.1.comp_continuous
        (continuous_inclusion (Set.preimage_mono (f := q) hV))).exists_open x
      refine ⟨N ∩ M, hN.inter hM, ⟨hxN, hxM⟩, ?_⟩
      intro y hy
      change (g (projectionOnOpen D C U V y)).val (inc(hV) y) = _
      have hgy : g (projectionOnOpen D C U V y) = g (projectionOnOpen D C U V x) :=
        hg y hy.1
      rw [hgy]
      exact ht y hy.2, by
      intro x y γ g' hg h₁ h₂
      have hxy : projectionOnOpen D C U V x = projectionOnOpen D C U V y :=
        Subtype.ext ((LevelSpace.mk_eq_mk (ι := diag) (Kf).subgroup x.val y.val).mpr
          ⟨γ, g', hg, h₁, h₂⟩)
      dsimp only [f]
      rw [← hxy]
      exact (g (projectionOnOpen D C U V x)).property.2 (inc(hV) x) (inc(hV) y) γ g' hg h₁ h₂⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hEval in
omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem assembleSection_bijective (V : Opens Sh) (hV : V ≤ O) :
    Function.Bijective (assembleSection D C ρ p U l O V hV) := by
  let π := projectionOnOpen D C U V
  have hπ := isQuotientMap_projectionOnOpen D C U V
  constructor
  · intro g g' h
    apply LocallyConstant.ext
    intro y
    obtain ⟨x, rfl⟩ := hπ.surjective y
    apply (hEval (inc(hV) x)).1
    exact congrArg (fun t : sections(V) => t.val x) h
  · intro t
    let e (x : Q(V)) := LinearEquiv.ofBijective (ev(O,inc(hV) x)) (hEval (inc(hV) x))
    let w (x : Q(V)) : sections(O) := (e x).symm (t.val x)
    have he (x : Q(V)) : (w x).val (inc(hV) x) = t.val x := (e x).apply_symm_apply _
    have hw : IsLocallyConstant w := by
      apply (IsLocallyConstant.iff_exists_open _).2
      intro x
      obtain ⟨N, hN, hxN, ht⟩ := t.property.1.exists_open x
      obtain ⟨M, hM, hxM, hx⟩ := ((w x).property.1.comp_continuous (continuous_inclusion
        (Set.preimage_mono (f := q) hV))).exists_open x
      refine ⟨N ∩ M, hN.inter hM, ⟨hxN, hxM⟩, ?_⟩
      intro y hy
      apply (hEval (inc(hV) y)).1
      change (w y).val (inc(hV) y) = (w x).val (inc(hV) y)
      rw [he, ht y hy.1]
      exact (he x).symm.trans (hx y hy.2).symm
    have hf : Function.FactorsThrough w π := by
      intro x y hxy
      obtain ⟨γ, g, hg, h₁, h₂⟩ := (LevelSpace.mk_eq_mk (ι := diag) (Kf).subgroup x.val y.val).mp
        (congrArg Subtype.val hxy)
      apply (hEval (inc(hV) y)).1
      change (w x).val (inc(hV) y) = (w y).val (inc(hV) y)
      rw [(w x).property.2 (inc(hV) x) (inc(hV) y) γ g hg h₁ h₂, he, he,
        t.property.2 x y γ g hg h₁ h₂]
    refine ⟨LocallyConstantQuotient.descend π hπ ⟨w, hw⟩ hf, ?_⟩
    apply Subtype.ext
    funext x
    change ((LocallyConstantQuotient.descend π hπ ⟨w, hw⟩ hf) (π x)).val (inc(hV) x) = _
    rw [LocallyConstantQuotient.descend_apply]
    exact he x

/-- If completed evaluation is bijective at every lift of an open, restriction to
that open is the constant sheaf with its completed section module as fiber. -/
def cmHarrisCompletedBettiSheafRestrictionConstantIso :
    (O.isOpenEmbedding.sheafPullback (ModuleCat.{0} S)).obj
      (cmHarrisCompletedBettiSheaf D C ρ p U l) ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of O)) (ModuleCat.{0} S)).obj
        (ModuleCat.of S sections(O)) := by
  let k := O.isOpenEmbedding.functor
  let M := ModuleCat.of S sections(O)
  let E := TopCat.constantModuleSheafIso (TopCat.of O) S M
  let e (V : Opens O) := (subOpenLocallyConstantEquiv O V S M).symm.trans
    (LinearEquiv.ofBijective (assembleSection D C ρ p U l O (k.obj V) (subOpenImage_le O V))
      (assembleSection_bijective D C ρ p U l O hEval (k.obj V) (subOpenImage_le O V)))
  refine ((fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of O))
    (ModuleCat.{0} S)).preimageIso ?_).symm ≪≫ E.symm
  refine NatIso.ofComponents (fun V => ?_) ?_
  · change ModuleCat.of S (LocallyConstant V.unop M) ≅
      ModuleCat.of S sections(k.obj V.unop)
    exact (e V.unop).toModuleIso
  intro V V' b
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  change LocallyConstant V.unop sections(O) at g
  apply Subtype.ext
  funext x
  let b' := (k.map b.unop).le
  let x' : Q(k.obj V.unop) := inc(b') x
  let y := (subOpenImageHomeomorph O V'.unop).symm (projectionOnOpen D C U (k.obj V'.unop) x)
  let y' := (subOpenImageHomeomorph O V.unop).symm (projectionOnOpen D C U (k.obj V.unop) x')
  have hPoint (V₀ : Opens O) (z : k.obj V₀) :
      ((((subOpenImageHomeomorph O V₀).symm z : V₀) : O) : Sh) = z.val := by
    rw [← subOpenImageHomeomorph_apply_coe O V₀,
      Homeomorph.apply_symm_apply]
  have hy : Set.inclusion b.unop.le y = y' := by
    apply Subtype.ext
    apply Subtype.ext
    change ((y : O) : Sh) = ((y' : O) : Sh)
    exact (hPoint V'.unop (projectionOnOpen D C U (k.obj V'.unop) x)).trans
      (hPoint V.unop (projectionOnOpen D C U (k.obj V.unop) x')).symm
  change (g (Set.inclusion b.unop.le y)).val (inc(subOpenImage_le O V'.unop) x) =
    (g y').val (inc(subOpenImage_le O V.unop) x')
  rw [hy]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
