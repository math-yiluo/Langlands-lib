import Langlands.Shimura.PEL.HarrisKottwitzLefschetzFrobenius
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerDescent
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerGlobalOperator
import Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement
import Langlands.ClassFieldTheory.Global.LocalUnitPowers

/-! # The λ-adic trace comparison for Lefschetz on a place model -/

noncomputable section

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor
  _root_.CategoryTheory.Limits Opposite
open NumberField IsDedekindDomain IsLocalRing
open Langlands.GaloisRepresentation Langlands.Geometry
open EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage EtaleTorsorTrace
  EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3000000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

universe wX wC wA wXB wCB wB

section Global

variable {R : Type} [CommRing R] {X : Scheme.{0}} {Γ : Type} [Group Γ] [Fintype Γ]
variable (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P)
variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]
  [HasDerivedCategory.{wC} (ModuleSheaf P.V.left R)] [HasDerivedCategory.{wA} (ModuleCat R)]

private theorem globalOperator_intertwines
    {L M : ℕᵒᵖ ⥤ ModuleSheaf X R} (e : L ≅ M) {r r' : X ⟶ X}
    {c : P.V.left ⟶ X} (φ : L ⋙ inverseImage r R ⟶ L) (φ' : M ⋙ inverseImage r' R ⟶ M)
    (v : L ⋙ inverseImage c R ⟶ L ⋙ inverseImage (proj P) R)
    (v' : M ⋙ inverseImage c R ⟶ M ⋙ inverseImage (proj P) R) (q : ℕ)
    (hφ : ∀ i, cohomologyPullbackWithCoefficients r R q (φ.app i) ≫
        (cohomology X R q).map (e.hom.app i) =
      (cohomology X R q).map (e.hom.app i) ≫
        cohomologyPullbackWithCoefficients r' R q (φ'.app i))
    (hv : ∀ i, (inverseImage c R).map (e.hom.app i) ≫ v'.app i =
      v.app i ≫ (inverseImage (proj P) R).map (e.hom.app i)) :
    globalOperator P hP q φ v ≫ (isoWhiskerRight e (cohomology X R q)).hom =
      (isoWhiskerRight e (cohomology X R q)).hom ≫ globalOperator P hP q φ' v' := by
  apply NatTrans.ext
  funext i
  have htrace := (inverseImageTrace P R hP q).naturality (e.hom.app i)
  simp only [Functor.comp_map] at htrace
  have hp :
      (cohomology X R q).map (e.hom.app i) ≫ cohomologyPullbackWithCoefficients c R q (v'.app i) =
      cohomologyPullbackWithCoefficients c R q (v.app i) ≫
        (cohomology P.V.left R q).map ((inverseImage (proj P) R).map (e.hom.app i)) := by
    simp only [cohomologyPullbackWithCoefficients, Category.assoc]
    rw [cohomologyPullback_naturality_assoc, ← (cohomology P.V.left R q).map_comp,
      hv, (cohomology P.V.left R q).map_comp]
  simp only [NatTrans.comp_app, isoWhiskerRight_hom, whiskerRight_app, globalOperator_app,
    stageTrace, inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    (cohomology P.V.left R q).map_id, Category.id_comp, Category.assoc]
  rw [← htrace, ← reassoc_of% hp, ← reassoc_of% (hφ i)]

end Global

open HarrisKottwitz

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable (v : Langlands.Global.FinitePlace F) {X : Scheme.{0}}
variable (f : X ⟶ Spec (.of (HeightOneSpectrum.valuationSubringAtPrime F v)))
variable {p : Langlands.Global.FinitePlace ℚ} (l : FinitePlacesAbove K p)
variable {π : CoefficientIntegers l.1}

local notation "A" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "I[" f "]" => inverseImage f A
local notation "J[" f "]" => inverseImage f O
local notation "Xs" => placeGeometricSpecialFibre v f
local notation "X₀" => placeClosedFibre v f
local notation "pr" => placeGeometricSpecialToClosedFibre v f
local notation "f₀" => placeClosedFibreStructure v f
local notation "res[" j "]" => placeGeometricSpecialMap v f (geometricFrobeniusLift v ^ j)
local notation "rel[" j "]" => placeGeometricSpecialFrobenius v f j

variable {Γ : Type} [Group Γ] [Fintype Γ] (P : Action (placeGeometricSpecialFibre v f).Etale Γ)
variable (hP : IsFiniteGeometricTorsor (placeGeometricSpecialFibre v f) P)
variable [HasDerivedCategory.{wX} (ModuleSheaf (placeGeometricSpecialFibre v f) (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wC} (ModuleSheaf P.V.left (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wA} (ModuleCat (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wXB} (ModuleSheaf (placeGeometricSpecialFibre v f) (CoefficientIntegers l.1))]
  [HasDerivedCategory.{wCB} (ModuleSheaf P.V.left (CoefficientIntegers l.1))]
  [HasDerivedCategory.{wB} (ModuleCat (CoefficientIntegers l.1))]
variable {C₀ : Scheme.{0}} {c₁ c₂ : C₀ ⟶ placeClosedFibre v f}
variable {prC : P.V.left ⟶ C₀} {c₂' : P.V.left ⟶ placeGeometricSpecialFibre v f} [Etale c₂']
variable (h₁ : proj P ≫ placeGeometricSpecialToClosedFibre v f = prC ≫ c₁)
variable (h₂ : c₂' ≫ placeGeometricSpecialToClosedFibre v f = prC ≫ c₂)
variable (L : ℕᵒᵖ ⥤ ModuleSheaf (placeClosedFibre v f) (HarrisCoefficientIntegers K p))
variable (α : L ⋙ inverseImage c₂ (HarrisCoefficientIntegers K p) ⟶
  L ⋙ inverseImage c₁ (HarrisCoefficientIntegers K p))

local notation "Lg" => L ⋙ I[pr]
local notation "Lπ" => cmHarrisUniformizerReduction l π L
local notation "Sπ" => Lπ ⋙ J[pr]
local notation "Ug" => cmHarrisUniformizerReduction l π Lg

/-- The coefficient map for the residue-field action on the original geometric system. -/
def cmHarrisResidueFrobeniusCoefficient (j : ℕ) : (Lg) ⋙ I[res[j]] ⟶ Lg :=
  (Functor.associator L I[pr] I[res[j]]).hom ≫
    Functor.whiskerLeft L
      (projectionInverseImageIso A pr pr res[j]
        (placeGeometricSpecialMap_closed v f (geometricFrobeniusLift v ^ j))).hom

/-- The Frobenius coefficient map on the geometric uniformizer reductions. -/
def cmHarrisUniformizerLefschetzCoefficient (j : ℕ) : (Sπ) ⋙ J[rel[j]] ⟶ Sπ :=
  (Functor.associator Lπ J[pr] J[rel[j]]).hom ≫
    Functor.whiskerLeft Lπ
      (frobeniusCoefficient (𝒪 := O) f₀ pr rel[j] j (placeGeometricSpecialFrobenius_closed v f j))

/-- In every cohomological degree the Harris correspondence with the residue
action has the trace of the Lefschetz operator with the closed-fibre
uniformizer coefficients. -/
theorem cmHarrisUniformizerLefschetz_trace {m e : ℕ} (he : 0 < e)
    (hπ : Associated (m : O) (π ^ e))
    (hL : IsPowerCokernelSystem (m : A) (Lg) id) (q j : ℕ) :
    letI := harrisCoefficientComponentAlgebra K p l
    lambdaTrace (FiniteCompletion K l.1)
        (globalOperator (𝒪 := A) P hP (S := Lg) q
          (cmHarrisResidueFrobeniusCoefficient v f L j) (correspondenceCoefficient h₁ h₂ α)) =
      lambdaTrace (FiniteCompletion K l.1)
        (globalOperator (𝒪 := O) P hP (S := Sπ) q (cmHarrisUniformizerLefschetzCoefficient v f l (π := π) L j)
          (correspondenceCoefficient h₁ h₂ (cmHarrisUniformizerCorrespondenceCoefficient l π c₁ c₂ α))) := by
  let := harrisCoefficientComponentAlgebra K p l
  let eU := cmHarrisUniformizerInverseImageIso l pr π L
  let αg := correspondenceCoefficient (𝒪 := A) h₁ h₂ α
  let απ := cmHarrisUniformizerCorrespondenceCoefficient l π c₁ c₂ α
  let φr := cmHarrisResidueFrobeniusCoefficient v f L j
  let φu := cmHarrisUniformizerPullbackCoefficient l res[j] π φr
  let αu := cmHarrisUniformizerCorrespondenceCoefficient l π (proj P) c₂' αg
  let φb := cmHarrisUniformizerLefschetzCoefficient v f l (π := π) L j
  let αb := correspondenceCoefficient h₁ h₂ απ
  let Tv := globalOperator (𝒪 := O) P hP (S := Ug) q φu αu
  let Tb := globalOperator (𝒪 := O) P hP (S := Sπ) q φb αb
  have htrace := cmHarrisUniformizer_globalOperator_trace l P hP φr αg he hπ hL q
  refine htrace.trans ?_
  have hF (i : ℕᵒᵖ) :
      cohomologyPullbackWithCoefficients rel[j] O q (φb.app i) ≫
          (cohomology Xs O q).map (eU.hom.app i) =
        (cohomology Xs O q).map (eU.hom.app i) ≫
          cohomologyPullbackWithCoefficients res[j] O q (φu.app i) := by
    have h := cohomologyPullbackWithCoefficients_placeLefschetzFrobenius v f ((Lπ).obj i) q j
    have hb : φb.app i =
        (frobeniusCoefficient (𝒪 := O) f₀ pr rel[j] j
          (placeGeometricSpecialFrobenius_closed v f j)).app ((Lπ).obj i) := by
      simp only [φb, cmHarrisUniformizerLefschetzCoefficient, NatTrans.comp_app, associator_hom_app,
        whiskerLeft_app, Category.id_comp]
    rw [hb, h]
    simp only [modelCohomologyPullback, cohomologyPullbackWithCoefficients, Category.assoc]
    rw [cohomologyPullback_naturality_assoc, ← (cohomology Xs O q).map_comp,
      ← (cohomology Xs O q).map_comp]
    exact congrArg (fun z => (cohomologyPullback res[j] O q).app _ ≫ (cohomology Xs O q).map z)
      (cmHarrisUniformizerPullbackCoefficient_over l π pr res[j]
        (placeGeometricSpecialMap_closed v f (geometricFrobeniusLift v ^ j)) L i).symm
  have hv (i : ℕᵒᵖ) :
      J[c₂'].map (eU.hom.app i) ≫ αu.app i =
        αb.app i ≫ J[proj P].map (eU.hom.app i) :=
    cmHarrisUniformizerCorrespondenceCoefficient_geometric l π h₁ h₂ α i
  have hc : Tb ≫ (isoWhiskerRight eU (cohomology Xs O q)).hom =
      (isoWhiskerRight eU (cohomology Xs O q)).hom ≫ Tv :=
    globalOperator_intertwines P hP eU φb φu αb αu q hF hv
  exact (EtaleCorrespondenceCoefficientRefinement.trace_baseChange_limMap_eq_of_intertwines
    (FiniteCompletion K l.1) (isoWhiskerRight eU (cohomology Xs O q)) Tb Tv hc).symm

local notation "k" => ResidueField (HeightOneSpectrum.valuationSubringAtPrime F v)
local notation "κ" => LocalResidueClosure v
local notation "s" => placeGeometricSpecialToResidueClosure v f
local notation "Kλ" => FiniteCompletion K l.1

variable [Smooth (placeClosedFibreStructure v f)] [IsProper (placeClosedFibreStructure v f)]
variable [IsFinite c₁] [Etale c₁] [IsProper c₂]

/-- The Lefschetz formula on a geometric special fibre, expressed using
the residue-action correspondence on the original Harris coefficients. -/
theorem cmHarrisUniformizerLefschetzFormula
    (B : FrobeniusCorrespondenceLefschetzStatement.{0, wXB, wCB, wB})
    {p₀ : ℕ} [Fact p₀.Prime] [v.asIdeal.LiesOver (rationalPrimePlace p₀).asIdeal]
    (hℓ : p ≠ rationalPrimePlace p₀)
    (hc : c₁ ≫ f₀ = c₂ ≫ f₀) (hC : IsPullback prC P.V.hom c₁ pr)
    (hs : c₂' ≫ s = P.V.hom ≫ s) {m e : ℕ} (he : 0 < e)
    (hπ : Associated (m : O) (π ^ e)) (hL : IsPowerCokernelSystem (m : A) (Lg) id)
    (hLπ : IsLisseReductionSystem Lπ) (j : ℕ) (hj : 0 < j) :
    letI := harrisCoefficientComponentAlgebra K p l
    Finite (fixedPoints s P.V.hom c₂' rel[j]) ∧
      ∃ N : ℕ, (∀ q : ℕ, N ≤ q →
        lambdaTrace Kλ (globalOperator (𝒪 := A) P hP (S := Lg) q
          (cmHarrisResidueFrobeniusCoefficient v f L j) (correspondenceCoefficient h₁ h₂ α)) = 0) ∧
        (∑ q ∈ Finset.range N, (-1 : Kλ) ^ q *
          lambdaTrace Kλ (globalOperator (𝒪 := A) P hP (S := Lg) q
            (cmHarrisResidueFrobeniusCoefficient v f L j) (correspondenceCoefficient h₁ h₂ α))) =
        fixedPointSum Kλ s (c₁' := P.V.hom) (c₂' := c₂') (Fj := rel[j])
          (cmHarrisUniformizerLefschetzCoefficient v f l (π := π) L j)
          (correspondenceCoefficient h₁ h₂ (cmHarrisUniformizerCorrespondenceCoefficient l π c₁ c₂ α)) := by
  let := harrisCoefficientComponentAlgebra K p l
  let : Algebra k κ := placeClosedResidueAlgebra v
  let : IsAlgClosure k κ := placeClosedResidue_isAlgClosure v
  let : IsAdicComplete (maximalIdeal O) O :=
    Langlands.ClassFieldTheory.Global.isAdicComplete_adicCompletionIntegers l.1
  let : Finite (ResidueField O) := Langlands.Global.CompletionResidue.finite_adicResidueField K l.1
  let : CharZero Kλ := charZero_of_injective_algebraMap (algebraMap K Kλ).injective
  let : CharZero O := (algebraMap O Kλ).charZero
  let απ := cmHarrisUniformizerCorrespondenceCoefficient l π c₁ c₂ α
  have hB := B k κ X₀ Xs C₀ f₀ pr s (placeGeometricSpecial_isPullback v f)
    c₁ c₂ hc Γ P hP prC hC c₂' h₂ hs O Kλ
    (coefficientResidueField_ringChar_ne v l hℓ) Lπ απ hLπ j hj rel[j]
    (placeGeometricSpecialFrobenius_closed v f j) (placeGeometricSpecialFrobenius_residue v f j)
  obtain ⟨_, hfinite, N, hN, hsum⟩ := hB
  have htr := fun q => cmHarrisUniformizerLefschetz_trace v f l P hP h₁ h₂ L α he hπ hL q j
  refine ⟨hfinite, N, ?_, ?_⟩
  · intro q hq
    rw [htr q]
    let T := globalOperator (𝒪 := O) P hP (S := Sπ) q
      (cmHarrisUniformizerLefschetzCoefficient v f l (π := π) L j)
      (correspondenceCoefficient h₁ h₂ απ)
    have : Subsingleton (lambdaSpace Kλ (Sπ ⋙ cohomology Xs O q)) := hN q hq
    have hzero : (limMap T).hom.baseChange Kλ = 0 := Subsingleton.elim _ _
    change lambdaTrace Kλ T = 0
    unfold lambdaTrace
    rw [hzero, map_zero]
  · simpa only [htr, cmHarrisUniformizerLefschetzCoefficient, απ] using hsum

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
