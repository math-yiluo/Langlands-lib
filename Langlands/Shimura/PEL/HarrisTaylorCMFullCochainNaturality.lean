import Langlands.Shimura.PEL.HarrisTaylorCMFullCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMFullDeRhamNaturality

/-! # Naturality of the fixed-level Harris CM cochain comparison -/

noncomputable section

open CategoryTheory NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 1500

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

section RelativeComplexMap

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Kg Lg M N : Type} [Group Kg] [LieRing Lg] [LieAlgebra ℂ Lg]
  (P : HarishChandraPair Kg Lg) [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]
  {ρM : Representation ℂ Kg M} {πM : Lg →ₗ⁅ℂ⁆ Module.End ℂ M}
  {ρN : Representation ℂ Kg N} {πN : Lg →ₗ⁅ℂ⁆ Module.End ℂ N}
  {X Y : CochainComplex (ModuleCat.{0} ℂ) ℕ}
  (s : ∀ q, P.cochains ρM πM q →ₗ[ℂ] X.X q)
  (t : ∀ q, P.cochains ρN πN q →ₗ[ℂ] Y.X q)
  (hs : ∀ q (c : P.cochains ρM πM q) (c' : P.cochains ρM πM (q + 1)),
    chevalleyEilenbergDifferential πM q c.1 = ⇑c'.1 → (X.d q (q + 1)).hom (s q c) = s (q + 1) c')
  (ht : ∀ q (c : P.cochains ρN πN q) (c' : P.cochains ρN πN (q + 1)),
    chevalleyEilenbergDifferential πN q c.1 = ⇑c'.1 → (Y.d q (q + 1)).hom (t q c) = t (q + 1) c')

private theorem relativeCohomologyToHomology_natural (φ : X ⟶ Y)
    (f : coefficientIntertwiners ρM πM ρN πN) (q : ℕ)
    (h : ∀ c : P.cochains ρM πM q, (φ.f q).hom (s q c) =
      t q ⟨f.1.compAlternatingMap c.1, P.compAlternatingMap_mem_cochains f q c.2⟩)
    (x : P.cohomology ρM πM q) :
    (HomologicalComplex.homologyMap φ q).hom (relativeCohomologyToHomology P X s hs q x) =
      relativeCohomologyToHomology P Y t ht q (P.cohomologyMap f q x) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let v : P.cocycles ρN πN q := ⟨f.1.compAlternatingMap u.1, P.compAlternatingMap_mem_cocycles f u.2⟩
  rw [relativeCohomologyToHomology_mk, P.cohomologyMap_mk f q u v.2, relativeCohomologyToHomology_mk]
  let uX := (X.liftCycles (relativeCocycleHom P X s q) (q + 1) (by simp)
    (relativeCocycleHom_d P X s hs q)).hom u
  let vY := (Y.liftCycles (relativeCocycleHom P Y t q) (q + 1) (by simp)
    (relativeCocycleHom_d P Y t ht q)).hom v
  have hu : (X.iCycles q).hom uX = s q ⟨u.1, u.2.1⟩ := by
    change (X.liftCycles (relativeCocycleHom P X s q) (q + 1) (by simp)
      (relativeCocycleHom_d P X s hs q) ≫ X.iCycles q).hom u = _
    rw [HomologicalComplex.liftCycles_i]
    rfl
  have hv : (Y.iCycles q).hom vY = t q ⟨v.1, v.2.1⟩ := by
    change (Y.liftCycles (relativeCocycleHom P Y t q) (q + 1) (by simp)
      (relativeCocycleHom_d P Y t ht q) ≫ Y.iCycles q).hom v = _
    rw [HomologicalComplex.liftCycles_i]
    rfl
  have hcycles : (HomologicalComplex.cyclesMap φ q).hom uX = vY := by
    apply (ModuleCat.mono_iff_injective (Y.iCycles q)).mp inferInstance
    change (HomologicalComplex.cyclesMap φ q ≫ Y.iCycles q).hom uX = (Y.iCycles q).hom vY
    rw [HomologicalComplex.cyclesMap_i, ModuleCat.hom_comp, LinearMap.comp_apply, hu, hv]
    exact h ⟨u.1, u.2.1⟩
  change (X.homologyπ q ≫ HomologicalComplex.homologyMap φ q).hom uX = (Y.homologyπ q).hom vY
  rw [HomologicalComplex.homologyπ_naturality]
  exact congrArg (Y.homologyπ q).hom hcycles

end RelativeComplexMap

namespace PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal
open Langlands.Analysis Langlands.Cohomology.TopologicalDerivedSections
  Langlands.Cohomology.CompactScalarExtensionMap

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  {K W : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup W] [Module K W]
  [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  {U V : SmallCMLevel D} (b : V ⟶ U)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "P" => D.archimedeanPair C
local notation "Kf(" S ")" => (inverseOpposite (S).obj).subgroup
local notation "Funs(" S ")" => cmHarrisFullLevelFunctions D S
local notation "Wℂ" => ℂ ⊗[K] W
local notation "ρT(" S ")" => cmHarrisFullTensorCompactAction D C S ρ
local notation "πT(" S ")" => cmHarrisFullTensorLieAction D C S ρ
local notation "ρF" => cmHarrisComplexCoefficientAction D ρ
local notation "Ω(" S ")" => sectionsComplex (cmHarrisFullFormComplex D C S ρF)
local notation "elt" => ((cmHarrisInverseOppositeLevel D).map b).element
local notation "σb" => (cmHarrisComplexPointTower D C).map b

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

private local instance {S : SmallCMLevel D} : AddCommGroup (Funs(S)) := Submodule.addCommGroup _

private local instance {S : SmallCMLevel D} : AddCommGroup (Funs(S) ⊗[ℂ] Wℂ) :=
  TensorProduct.addCommGroup (R := ℂ) (M := Funs(S)) (N := Wℂ)

private local instance {S : SmallCMLevel D} : LieRing (Module.End ℂ (Funs(S) ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := Funs(S) ⊗[ℂ] Wℂ))

/-- Finite right translation on the fixed-level smooth functions, tensored with the identity
on the complex coefficient representation. -/
abbrev cmHarrisFullLevelTensorTranslate : coefficientIntertwiners (ρT(U)) (πT(U)) (ρT(V)) (πT(V)) :=
  tensorRightCoefficientIntertwiners (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ)
    (fixedLevelTranslate (U := Kf(U)) (U' := Kf(V)) (D.rationalKAction C) (D.rationalLie C)
      (D.rationalFiniteAction_rationalKAction C) (D.rationalFiniteAction_rationalLie C)
      elt ((cmHarrisInverseOppositeLevel D).map b).respects)

/-- Pullback along a finite transporter on the complexes of global forms. -/
abbrev cmHarrisFullFormSectionsPullback : Ω(U) ⟶ Ω(V) :=
  sectionsPushforwardMap ℂ σb (cmHarrisFullFormComplexPullback D C b ρF)

local notation "f" => cmHarrisFullLevelTensorTranslate D C ρ b
local notation "φ" => cmHarrisFullFormSectionsPullback D C ρ b

omit [IsScalarTower ℚ F A] in
private theorem cmHarrisFullCochainSection_natural (q : ℕ)
    (c : cmHarrisFullRelativeCochains D C U ρ q) :
    ((φ).f q).hom (cmHarrisFullCochainSection D C U ρ q c) =
      cmHarrisFullCochainSection D C V ρ q
        ⟨(f).1.compAlternatingMap c.1, (P).compAlternatingMap_mem_cochains (f) q c.2⟩ := by
  have hp := sectionsPushforwardMap_f ℂ σb (cmHarrisFullFormComplexPullback D C b ρF) q
  change (φ).f q = _ at hp
  rw [hp]
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  obtain ⟨h, Y, hh, rfl⟩ := @exists_harrisBallFrame_eq r I _ _ d q x.1.1.val x.1.1.2 w
  change cmHarrisFullCochainFormOnSlice D C U ρ c x.1.2.1.ofTopology (x.1.2.2 * elt) x.1.1.val _ =
    cmHarrisFullCochainFormOnSlice D C V ρ
      ⟨(f).1.compAlternatingMap c.1, (P).compAlternatingMap_mem_cochains (f) q c.2⟩
      x.1.2.1.ofTopology x.1.2.2 x.1.1.val _
  rw [← hh, cmHarrisFullCochainFormOnSlice_frame, cmHarrisFullCochainFormOnSlice_frame]
  simp only [LinearMap.compAlternatingMap_apply]
  exact (cmHarrisFullTwistedTensorEval_translate D U C ρ V elt
    ((cmHarrisInverseOppositeLevel D).map b).respects _ _ _).symm

omit [IsScalarTower ℚ F A] in
/-- Under the cohomology comparison, the map induced by finite right translation agrees with
pullback of forms along the transporter on the Harris CM tower. -/
theorem cmHarrisFullCochainCohomologyEquiv_naturality (q : ℕ)
    (x : (P).cohomology (ρT(U)) (πT(U)) q) :
    (HomologicalComplex.homologyMap (φ) q).hom (cmHarrisFullCochainCohomologyEquiv D C U ρ q x) =
      cmHarrisFullCochainCohomologyEquiv D C V ρ q ((P).cohomologyMap (f) q x) :=
  relativeCohomologyToHomology_natural (P) (X := Ω(U)) (Y := Ω(V))
    (cmHarrisFullCochainSection D C U ρ)
    (cmHarrisFullCochainSection D C V ρ)
    (fun _ => cmHarrisFullCochainSection_d D C U ρ)
    (fun _ => cmHarrisFullCochainSection_d D C V ρ)
    (φ) (f) q (cmHarrisFullCochainSection_natural D C ρ b q) x

end PEL.HarrisTaylorCMWeilLevel
end Langlands.Shimura
