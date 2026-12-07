import Langlands.Shimura.PEL.HarrisKottwitzStageSpecialization
import Langlands.Shimura.PEL.HarrisKottwitzModelNormalTorsor
import Langlands.Geometry.EtaleTorsorStageTraceSquare
import Langlands.Shimura.PEL.HarrisKottwitzPlaceSpecializationNaturality
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage

/-! # Specialization of the trace of a normal inclusion of Harris levels

For a finite geometric torsor over a smooth proper model at a finite place `v`, and a finite
locally constant coefficient sheaf killed by a natural number prime to `v`, the specialization
isomorphisms carry `|Γ|` times the trace of the generic torsor to `|Γ|` times the trace of the
torsor of geometric special fibres (`placeSpecialization_stageTrace`). Applied to the torsor of a
normal inclusion `V ≤ U` of levels of the Harris CM tower and its model over the coefficient
models at `v`, this specializes the trace half of the Hecke operators
(`cmHarrisNormalStageTrace_specialization`, with the special-fibre trace
`cmHarrisSpecialNormalStageTrace`). -/

noncomputable section

universe u w₁ w₂ wS wR wX wY wZ wW wX' wY' wZ' wW'

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.PEL.HarrisKottwitz

open Langlands.Cohomology Langlands.Geometry EtaleInverseImage EtaleDerivedSections
open EtaleDerivedGlobalPullback

section Mixed

variable {X Y X₁ Y₁ : Scheme.{u}} {R : Type u} [CommRing R]
  [HasDerivedCategory.{w₁} (ModuleSheaf X₁ R)] [HasDerivedCategory.{w₂} (ModuleSheaf Y₁ R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {Φ : Y ⟶ X} {𝓕 : ModuleSheaf X R} {𝓖 : ModuleSheaf Y R}

/-- The mixed pullback along `g` over `Φ` with coefficient map `a` is cohomological pullback
along `g` with coefficient map the square comparison of inverse images followed by `q^* a`. -/
theorem modelMixedPullback_eq (a : (inverseImage Φ R).obj 𝓕 ⟶ 𝓖) (n : ℕ) {p : X₁ ⟶ X}
    {q : Y₁ ⟶ Y} (g : Y₁ ⟶ X₁) (hg : g ≫ p = q ≫ Φ) :
    modelMixedPullback a n g hg =
      cohomologyPullbackWithCoefficients g R n
        (squareInverseImageMap R p q Φ g hg.symm 𝓕 ≫ (inverseImage q R).map a) := by
  have h1 := projectionInverseImageIso_congr_comp R p g rfl hg 𝓕
  have h2 := projectionInverseImageIso_congr_comp R Φ q rfl hg.symm 𝓕
  simp only [modelMixedPullback, modelCohomologyPullback, modelCoefficientChange,
    cohomologyPullbackWithCoefficients, squareInverseImageMap, CategoryTheory.Functor.map_comp,
    Category.assoc]
  rw [← h1]
  have e : (projectionInverseImageIso R Φ (g ≫ p) q hg.symm).app 𝓕 =
      (projectionInverseImageIso R Φ (q ≫ Φ) q rfl).app 𝓕 ≪≫
        (inverseImageCongr R hg.symm).app 𝓕 :=
    Iso.ext (by rw [Iso.trans_hom, Iso.app_hom, Iso.app_hom, Iso.app_hom]; exact h2.symm)
  have h3 := congrArg Iso.inv e
  simp only [Iso.app_inv, Iso.trans_inv, inverseImageCongr_inv_app] at h3
  rw [h3]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

end Mixed

section Intertwining

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]

/-- Let `res : HU ⟶ HV` and `T : HV ⟶ HU` satisfy `res ≫ T = N`, and let `resS : SU ⟶ SV` and
`TS : SV ⟶ SU`. If isomorphisms `sU : HU ≅ SU` and `sV : HV ≅ SV` carry `res` to `resS` and
`T ≫ res` to `TS ≫ resS`, then they carry `N • T` to `N • TS`. -/
theorem nsmul_comp_eq_of_intertwining {HU HV SU SV : 𝒞} (res : HU ⟶ HV) (T : HV ⟶ HU)
    (sU : HU ≅ SU) (sV : HV ≅ SV) (resS : SU ⟶ SV) (TS : SV ⟶ SU) (N : ℕ)
    (h : res ≫ T = N • 𝟙 HU) (hR : res ≫ sV.hom = sU.hom ≫ resS)
    (hD : (T ≫ res) ≫ sV.hom = sV.hom ≫ TS ≫ resS) :
    N • (T ≫ sU.hom) = N • (sV.hom ≫ TS) := by
  have hR' : resS ≫ sV.inv = sU.inv ≫ res := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hR, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hD' : T ≫ res = sV.hom ≫ TS ≫ resS ≫ sV.inv := by
    rw [(Iso.eq_comp_inv sV).mpr hD]
    simp only [Category.assoc]
  calc N • (T ≫ sU.hom) = T ≫ (res ≫ T) ≫ sU.hom := by
        rw [h, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul]
    _ = (T ≫ res) ≫ T ≫ sU.hom := by simp only [Category.assoc]
    _ = sV.hom ≫ TS ≫ sU.inv ≫ (res ≫ T) ≫ sU.hom := by
        rw [hD']
        simp only [Category.assoc]
        rw [reassoc_of% hR']
    _ = N • (sV.hom ≫ TS) := by
        rw [h]
        simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
          Iso.inv_hom_id, Category.comp_id]

end Intertwining

/-! ## Specialization of the trace along a torsor over a place model -/

section PlaceTrace

open Langlands.Geometry.EtaleTorsorTrace Langlands.Shimura.Coefficients
  Langlands.Geometry.EtalePullback

/-- A natural number that kills a sheaf kills its inverse images. -/
theorem inverseImage_nsmul_id_eq_zero {X Z : Scheme.{u}} {R : Type u} [CommRing R]
    (f : Z ⟶ X) {𝓕 : ModuleSheaf X R} {N : ℕ} (hN : N • 𝟙 𝓕 = 0) :
    N • 𝟙 ((inverseImage f R).obj 𝓕) = 0 := by
  rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_nsmul, hN,
    CategoryTheory.Functor.map_zero]

section Factor

variable {X Z : Scheme.{u}} {Γ : Type u} [Group Γ] [Fintype Γ] (Q : Action X.Etale Γ)
  (P : Action Z.Etale Γ) (R : Type u) [CommRing R] {f : Z ⟶ X} {w : P.V.left ⟶ Q.V.left}
  (hw : w ≫ proj Q = proj P ≫ f) (hP : IsFiniteGeometricTorsor Z P)
  [HasDerivedCategory.{wZ} (ModuleSheaf Z R)] [HasDerivedCategory.{wW} (ModuleSheaf P.V.left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {𝓕 : ModuleSheaf X R} {𝓖 : ModuleSheaf Q.V.left R}

omit [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
  [HasDerivedCategory.{wW} (ModuleSheaf P.V.left R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)] in
/-- The trace of `P` with the reverse coefficient map induced by `δ : 𝓖 ⟶ (proj Q)^* 𝓕` is the
cohomology of `w^* δ` followed by the trace with the reverse coefficient map induced by the
identity of `(proj Q)^* 𝓕`. -/
theorem stageTrace_squareReverse (n : ℕ) (δ : 𝓖 ⟶ (inverseImage (proj Q) R).obj 𝓕) :
    stageTrace P R hP n rfl ((inverseImage f R).obj 𝓕) (squareReverse Q P R hw δ) =
      (cohomology P.V.left R n).map ((inverseImage w R).map δ) ≫
        stageTrace P R hP n rfl ((inverseImage f R).obj 𝓕) (squareReverse Q P R hw (𝟙 _)) := by
  simp only [stageTrace, squareReverse, CategoryTheory.Functor.map_id, Category.id_comp,
    CategoryTheory.Functor.map_comp, Category.assoc]

omit [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
  [HasDerivedCategory.{wW} (ModuleSheaf P.V.left R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)] in
/-- The trace with a reverse coefficient map is natural in the coefficients: maps `c : F ⟶ F'`
on the base and `d : G ⟶ G'` on the total scheme that are compatible with the reverse
coefficient maps `δ` and `δ'` intertwine the two traces. -/
theorem stageTrace_naturality (n : ℕ) {π : P.V.left ⟶ Z} (e : π = proj P)
    {F F' : ModuleSheaf Z R} {G G' : ModuleSheaf P.V.left R} (c : F ⟶ F') (d : G ⟶ G')
    (δ : G ⟶ (inverseImage π R).obj F) (δ' : G' ⟶ (inverseImage (proj P) R).obj F')
    (h : δ ≫ (inverseImage π R).map c ≫ (inverseImageCongr R e).hom.app F' = d ≫ δ') :
    stageTrace P R hP n e F δ ≫ (cohomology Z R n).map c =
      (cohomology P.V.left R n).map d ≫ stageTrace P R hP n rfl F' δ' := by
  subst e
  simp only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at h
  simp only [stageTrace, inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Category.assoc]
  have hn := (inverseImageTrace P R hP n).naturality c
  simp only [Functor.comp_map] at hn
  rw [← hn, ← CategoryTheory.Functor.map_comp_assoc, h, CategoryTheory.Functor.map_comp_assoc]

end Factor

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "O" => IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F v

variable {X : Scheme.{u}} (fX : X ⟶ Spec (.of O)) {Γ : Type u} [Group Γ]
  (Q : Action X.Etale Γ) (fQ : Q.V.left ⟶ Spec (.of O)) (hY : Q.V.hom ≫ fX = fQ)

local notation "Ps" => placeSpecialAction v fX Q fQ hY
local notation "pSX" => placeGeometricSpecialProjection v fX
local notation "pSY" => placeGeometricSpecialProjection v fQ

/-- The geometric special fibre of the total scheme of `Q` maps to the total scheme over the
projection of the action on geometric special fibres. -/
theorem placeSpecialAction_square : pSY ≫ proj Q = proj (Ps) ≫ pSX :=
  (placeGeometricSpecialFibreMap_over v fX fQ Q.V.hom hY).symm

/-- The deck transformations of the action on geometric special fibres lie over those of
`Q`. -/
theorem placeSpecialAction_deck_square (γ : Γ) : deck (Ps) γ ≫ pSY = pSY ≫ deck Q γ :=
  placeGeometricSpecialFibreMap_over v fQ fQ _ _

instance placeSpecialAction_hasDerivedCategory {R : Type u} [CommRing R]
    [HasDerivedCategory.{wW'} (ModuleSheaf (placeGeometricSpecialFibre v fQ) R)] :
    HasDerivedCategory.{wW'} (ModuleSheaf (Ps).V.left R) :=
  ‹HasDerivedCategory.{wW'} (ModuleSheaf (placeGeometricSpecialFibre v fQ) R)›

variable [Fintype Γ]
  {Xbar : Scheme.{u}} {pbarX : Xbar ⟶ X} {sbarX : Xbar ⟶ Spec (.of (AlgebraicClosure F))}
  (sqX : IsPullback pbarX sbarX fX (placeGeometricGenericPoint v))
  (P : Action Xbar.Etale Γ) {pbarY : P.V.left ⟶ Q.V.left}
  {sbarY : P.V.left ⟶ Spec (.of (AlgebraicClosure F))}
  (sqY : IsPullback pbarY sbarY fQ (placeGeometricGenericPoint v))
  (hw : pbarY ≫ proj Q = proj P ≫ pbarX) (hs : proj P ≫ sbarX = sbarY)
  (hσ : ∀ γ, deck P γ ≫ pbarY = pbarY ≫ deck Q γ) (hsσ : ∀ γ, deck P γ ≫ sbarY = sbarY)
  [Smooth fX] [IsProper fX] [Smooth fQ] [IsProper fQ] {R : Type u} [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf Xbar R)]
  [HasDerivedCategory.{wY} (ModuleSheaf (placeStrictModel v fX) R)]
  [HasDerivedCategory.{wZ} (ModuleSheaf (placeCompletedGenericFibre v fX) R)]
  [HasDerivedCategory.{wW} (ModuleSheaf (placeGeometricSpecialFibre v fX) R)]
  [HasDerivedCategory.{wX'} (ModuleSheaf P.V.left R)]
  [HasDerivedCategory.{wY'} (ModuleSheaf (placeStrictModel v fQ) R)]
  [HasDerivedCategory.{wZ'} (ModuleSheaf (placeCompletedGenericFibre v fQ) R)]
  [HasDerivedCategory.{wW'} (ModuleSheaf (placeGeometricSpecialFibre v fQ) R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  (hP : IsFiniteGeometricTorsor Xbar P) (hQ : IsFiniteGeometricTorsor X Q)
  {𝓕 : ModuleSheaf X R} {N : ℕ} (hN₀ : N ≠ 0) (hNO : IsUnit (N : O))
  (h𝓕 : IsFiniteLocallyConstantEtaleSheaf 𝓕) (hN : N • 𝟙 𝓕 = 0)

include hs hσ hsσ in
/-- **Specialization of the trace with pulled-back coefficients.** Let `Q` be a finite
geometric `Γ`-torsor over a smooth proper model `X` at `v` whose total scheme is smooth and
proper over the trait, and let `P` be a finite geometric `Γ`-torsor over the geometric generic
fibre `X̄` lying over `Q`, with total scheme the geometric generic fibre of the total scheme of
`Q`. For a finite locally constant sheaf `𝓕` on `X` killed by a natural number `N` that is a
unit at `v`, the specialization isomorphisms carry `|Γ|` times the trace of `P` with
coefficients pulled back from `𝓕` to `|Γ|` times the trace of the induced torsor on geometric
special fibres. -/
theorem placeSpecialization_stageTrace_pullbackCoefficient (n : ℕ) :
    Fintype.card Γ • (stageTrace P R hP n rfl ((inverseImage pbarX R).obj 𝓕)
        (squareReverse Q P R hw (𝟙 _)) ≫
          (placeGeometricSpecializationIso v fX sqX 𝓕 hN₀ hNO h𝓕 hN n).hom) =
      Fintype.card Γ • ((placeGeometricSpecializationIso v fQ sqY
          ((inverseImage (proj Q) R).obj 𝓕) hN₀ hNO (h𝓕.inverseImage (proj Q))
          (inverseImage_nsmul_id_eq_zero (proj Q) hN) n).hom ≫
        stageTrace (Ps) R (placeSpecialAction_isFiniteGeometricTorsor v fX Q fQ hY hQ) n rfl
          ((inverseImage (pSX) R).obj 𝓕)
          (squareReverse Q (Ps) R (placeSpecialAction_square v fX Q fQ hY) (𝟙 _))) := by
  have h𝓖 := h𝓕.inverseImage (proj Q)
  have hN' := inverseImage_nsmul_id_eq_zero (proj Q) hN
  have h1 := pullback_stageTrace_square Q P R hw hP n (𝟙 ((inverseImage (proj Q) R).obj 𝓕))
    (𝟙 ((inverseImage (proj Q) R).obj 𝓕)) 1 (by rw [one_smul, Category.comp_id])
  rw [one_mul] at h1
  refine nsmul_comp_eq_of_intertwining _ _ _ _
    (cohomologyPullbackWithCoefficients (proj (Ps)) R n
      (squareCoefficient Q (Ps) R (placeSpecialAction_square v fX Q fQ hY) (𝟙 _))) _ _ h1 ?_ ?_
  · have e1 := modelMixedPullback_eq (𝟙 ((inverseImage (proj Q) R).obj 𝓕)) n (proj P) hw.symm
    have e2 := modelMixedPullback_eq (𝟙 ((inverseImage (proj Q) R).obj 𝓕)) n (proj (Ps))
      (placeSpecialAction_square v fX Q fQ hY).symm
    have h2 := placeGeometricSpecializationIso_modelNaturality v fX fQ (proj Q) hY sqX sqY
      (proj P) hw.symm hs (𝟙 _) hN₀ hN₀ hNO hNO h𝓕 h𝓖 hN hN' n
    simp only [squareCoefficient, squareInverseImageIso_hom]
    rw [← e1, ← e2]
    exact h2
  · rw [stageTrace_pullback_square Q P R hw hσ hP n (𝟙 _) (𝟙 _),
      stageTrace_pullback_square Q (Ps) R (placeSpecialAction_square v fX Q fQ hY)
        (placeSpecialAction_deck_square v fX Q fQ hY)
        (placeSpecialAction_isFiniteGeometricTorsor v fX Q fQ hY hQ) n (𝟙 _) (𝟙 _),
      Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have e1 := modelMixedPullback_eq (deckCoefficient Q R γ (𝟙 ((inverseImage (proj Q) R).obj 𝓕))
      (𝟙 ((inverseImage (proj Q) R).obj 𝓕))) n (deck P γ) (hσ γ)
    have e2 := modelMixedPullback_eq (deckCoefficient Q R γ (𝟙 ((inverseImage (proj Q) R).obj 𝓕))
      (𝟙 ((inverseImage (proj Q) R).obj 𝓕))) n (deck (Ps) γ)
      (placeSpecialAction_deck_square v fX Q fQ hY γ)
    have h2 := placeGeometricSpecializationIso_modelNaturality v fQ fQ (deck Q γ)
      (deck_comp_structure v fX Q fQ hY γ) sqY sqY (deck P γ) (hσ γ) (hsσ γ)
      (deckCoefficient Q R γ (𝟙 ((inverseImage (proj Q) R).obj 𝓕))
        (𝟙 ((inverseImage (proj Q) R).obj 𝓕))) hN₀ hN₀ hNO hNO h𝓖 h𝓖 hN' hN' n
    rw [← e1, ← e2]
    exact h2

variable {𝓖 : ModuleSheaf Q.V.left R} {N' : ℕ} (hN'₀ : N' ≠ 0) (hN'O : IsUnit (N' : O))
  (h𝓖 : IsFiniteLocallyConstantEtaleSheaf 𝓖) (hN' : N' • 𝟙 𝓖 = 0)

include hs hσ hsσ in
/-- **Specialization of the trace with a reverse coefficient map.** In the situation of
`placeSpecialization_stageTrace_pullbackCoefficient`, let `𝓖` be a finite locally constant
sheaf on the total scheme of `Q`, killed by a natural number `N'` that is a unit at `v`, and let
`δ : 𝓖 ⟶ (proj Q)^* 𝓕`. The specialization isomorphisms carry `|Γ|` times the trace of `P` with
the reverse coefficient map induced by `δ` to `|Γ|` times the trace of the induced torsor on
geometric special fibres with the reverse coefficient map induced by `δ`. -/
theorem placeSpecialization_stageTrace (n : ℕ) (δ : 𝓖 ⟶ (inverseImage (proj Q) R).obj 𝓕) :
    Fintype.card Γ • (stageTrace P R hP n rfl ((inverseImage pbarX R).obj 𝓕)
        (squareReverse Q P R hw δ) ≫
          (placeGeometricSpecializationIso v fX sqX 𝓕 hN₀ hNO h𝓕 hN n).hom) =
      Fintype.card Γ • ((placeGeometricSpecializationIso v fQ sqY 𝓖 hN'₀ hN'O h𝓖 hN' n).hom ≫
        stageTrace (Ps) R (placeSpecialAction_isFiniteGeometricTorsor v fX Q fQ hY hQ) n rfl
          ((inverseImage (pSX) R).obj 𝓕)
          (squareReverse Q (Ps) R (placeSpecialAction_square v fX Q fQ hY) δ)) := by
  have h0 := placeSpecialization_stageTrace_pullbackCoefficient v fX Q fQ hY sqX P sqY hw hs hσ
    hsσ hP hQ hN₀ hNO h𝓕 hN n
  have hnat := placeGeometricSpecializationIso_naturality v fQ sqY δ hN'₀ hN₀ hN'O hNO h𝓖
    (h𝓕.inverseImage (proj Q)) hN' (inverseImage_nsmul_id_eq_zero (proj Q) hN) n
  rw [stageTrace_squareReverse Q P R hw hP n δ,
    stageTrace_squareReverse Q (Ps) R (placeSpecialAction_square v fX Q fQ hY)
      (placeSpecialAction_isFiniteGeometricTorsor v fX Q fQ hY hQ) n δ,
    Category.assoc, ← Preadditive.comp_nsmul, h0, Preadditive.comp_nsmul, ← Category.assoc,
    hnat, Category.assoc]
  rfl

end PlaceTrace

end Langlands.Shimura.PEL.HarrisKottwitz

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
open Langlands.Shimura.PEL.HarrisKottwitz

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
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D)


local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" U:max => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U
local notation "πU" U:max => (cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).app U
local notation "geometricOver" U:max => (cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U

variable (v : Global.FinitePlace F)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "systemAt" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry
  (hRigid U)

local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "geometricOverTower" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "projection" => cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "normalTorsor" U:max V:max hVU:max =>
  cmGeometricNormalEtaleAction_of_dominantCriterion D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U V hVU existence geometry
    (hRigid U) DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}
local notation "normalTorsorProp" U:max V:max hVU:max =>
  cmGeometricNormalEtaleAction_isFiniteGeometricTorsor_of_dominantCriterion D C
    preservation composition unitCoherence associativity comparison symmetry stability square
    universality dualityNaturality polarizationStability compatibility h htor q U V hVU
    existence geometry (hRigid U) DominantUnramifiedEtaleProof.dominantUnramifiedEtale.{0}

attribute [local instance] CMHarrisCoefficientModel.smooth CMHarrisCoefficientModel.proper

/-! ## The geometric generic torsor of a normal inclusion over its model torsor -/

section NormalSquare

open Langlands.Geometry.EtaleTorsorTrace

variable (U V : SmallCMLevel D)
  (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
  (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
  (Ψ : MV.model.left ⟶ MU.model.left) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  (hΨg : MV.genericInclusion ≫ Ψ =
    (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)

include hΨg in
/-- The model `Ψ` of the inclusion `V ≤ U` lies under the geometric tower map of the inclusion,
through the generic inclusions of the models composed with the geometric projections. -/
theorem cmHarrisModelNormal_geometricSquare :
    ((πU V) ≫ MV.genericInclusion) ≫ Ψ =
      (geometricSchemes).map (smallCMInclusion D hVU) ≫ (πU U) ≫ MU.genericInclusion := by
  rw [Category.assoc, hΨg, ← Category.assoc, ← Category.assoc]
  congr 1
  exact ((projection).naturality (smallCMInclusion D hVU)).symm

omit [Module.Finite ℚ A] in
/-- The geometric tower map of the inclusion `V ≤ U` lies over the geometric generic point. -/
theorem cmGeometricSchemeTower_map_inclusion_over :
    (geometricSchemes).map (smallCMInclusion D hVU) ≫ (geometricOver U).hom =
      (geometricOver V).hom :=
  Over.w ((geometricOverTower).map (smallCMInclusion D hVU))

variable [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
  (φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left))
  (hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
    (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion)

include hjφ in
/-- The deck transformations of the geometric torsor of `V ≤ U` lie over the model
endomorphisms `φ γ`. -/
theorem cmHarrisModelNormal_geometricDeckSquare (γ : SmallCMResidualGroup D U V) :
    deck (normalTorsor U V hVU) γ ≫ (πU V) ≫ MV.genericInclusion =
      ((πU V) ≫ MV.genericInclusion) ≫ φ γ := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
    change (geometricSchemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ (πU V) ≫
      MV.genericInclusion = _
    rw [Category.assoc, hjφ g, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (projection).naturality (smallCMNormalInverseArrow D U V hVU g)

omit [Module.Finite ℚ A] in
/-- The deck transformations of the geometric torsor of `V ≤ U` lie over the geometric generic
point. -/
theorem cmGeometricNormalDeck_over (γ : SmallCMResidualGroup D U V) :
    deck (normalTorsor U V hVU) γ ≫ (geometricOver V).hom = (geometricOver V).hom := by
  induction γ using QuotientGroup.induction_on with
  | H g => exact Over.w ((geometricOverTower).map (smallCMNormalInverseArrow D U V hVU g))

end NormalSquare

/-! ## Specialization of geometric pullbacks with coefficients -/

section Pullback

open Langlands.Geometry.EtaleTorsorTrace

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar U) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

local notation "eStage" U:max M:max degree:max => cmHarrisCohomologySpecializationNatIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence
  geometry (hRigid U) M degree

/-- Let `T` be a morphism from the level scheme of `U` to that of `V` with a lift `T̄` to the
geometric levels over `F̄`, and let `τ : T^* 𝓢V_k ⟶ 𝓢U_k` be a map of stage-`k` coefficient
sheaves. Let `Φ : MU ⟶ MV` be a morphism of coefficient models at `v` over the trait restricting
to `T` on generic fibres, and let `a : Φ^* 𝓜V_k ⟶ 𝓜U_k` restrict on the generic fibre of `MU`
to `τ`, read through the generic comparisons of the two models. Then cohomological pullback
along `T̄` with coefficient map `τ` is carried by the specialization isomorphisms of `U` and `V`
to the mixed pullback along the induced map of geometric special fibres with coefficient map
`a`. -/
theorem cmHarrisPullback_specialization (degree : ℕ) {U V : SmallCMLevel D} (k : ℕᵒᵖ)
    (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
    (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
    (T : (levelOver U).left ⟶ (levelOver V).left) (Tbar : (Xbar U) ⟶ (Xbar V))
    (hT : (πU U) ≫ T = Tbar ≫ (πU V))
    (hΦs : Tbar ≫ (geometricOver V).hom = (geometricOver U).hom)
    (Φ : MU.model.left ⟶ MV.model.left) (hΦ : Φ ≫ MV.model.hom = MU.model.hom)
    (hA : MU.genericInclusion ≫ Φ = T ≫ MV.genericInclusion)
    (τ : (inverseImage T Rcoeff).obj ((systemAt V).obj k) ⟶ (systemAt U).obj k)
    (a : (inverseImage Φ Rcoeff).obj (MV.coefficients.obj k) ⟶ MU.coefficients.obj k)
    (ha : (inverseImage MU.genericInclusion Rcoeff).map a =
      (projectionInverseImageIso Rcoeff Φ (T ≫ MV.genericInclusion) MU.genericInclusion
          hA).hom.app (MV.coefficients.obj k) ≫
        (projectionInverseImageIso Rcoeff MV.genericInclusion (T ≫ MV.genericInclusion) T
          rfl).inv.app (MV.coefficients.obj k) ≫
        (inverseImage T Rcoeff).map (MV.genericComparison.app k).hom ≫ τ ≫
          (MU.genericComparison.app k).inv) :
    cohomologyPullbackWithCoefficients Tbar Rcoeff degree
        (squareInverseImageMap Rcoeff (πU V) (πU U) T Tbar hT ((systemAt V).obj k) ≫
          (inverseImage (πU U) Rcoeff).map τ) ≫ (eStage U MU degree).hom.app k =
      (eStage V MV degree).hom.app k ≫
        cmHarrisSpecialStageMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid MU MV Φ hΦ
          k a degree := by
  have h1 := geometricModelTransition_cohomology hA hT (MU.genericComparison.app k)
    (MV.genericComparison.app k) τ a ha degree
  have h2 := placeGeometricSpecializationIso_modelNaturality v MV.model.hom MU.model.hom Φ hΦ
    (cmHarrisCoefficientModel_geometricPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid V MV)
    (cmHarrisCoefficientModel_geometricPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U MU)
    _ (geometricModel_comm hA hT) hΦs a
    (cmHarrisCoefficientModel_annihilator_ne_zero D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid V MV k)
    (cmHarrisCoefficientModel_annihilator_ne_zero D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U MU k)
    (cmHarrisCoefficientModel_annihilator_isUnit D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid V MV k)
    (cmHarrisCoefficientModel_annihilator_isUnit D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U MU k)
    (MV.finiteLocallyConstant k) (MU.finiteLocallyConstant k) (MV.annihilated k)
    (MU.annihilated k) degree
  unfold cmHarrisSpecialStageMap
  rw [cmHarrisCohomologySpecializationNatIso_hom_app, cmHarrisCohomologySpecializationNatIso_hom_app]
  simp only [Category.assoc]
  rw [← h2]
  exact (reassoc_of% h1) _

local notation "Galois" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "geometricGaloisSchemes" => cmScaledGeometricGaloisSchemes D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ
local notation "inclusionArrow" hVU:max s:max e:max he:max k:max =>
  cmScaledGaloisArrow D ℓ ρ (cmScaledInclusion D ρ ℓ hVU s e he) (𝟙 k) (1 : Galois)
local notation "modelTorsor" => cmHarrisModelNormalTorsor D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ
local notation "specialTorsor" => cmHarrisSpecialNormalTorsor D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ
local notation "eπ" => (cmScaledGeometricGaloisSchemes_map_inclusion D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ hVU e e he k).trans
    (cmGeometricNormalEtaleAction_proj D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid U V hVU).symm

omit [∀ U : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar U) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)] in
/-- The trace on geometric special fibres at `v` of the torsor of a normal inclusion `V ≤ U`
modelled by `Ψ` and `φ`: the trace `H^d(X̄ˢ_V, pˢ_V^* 𝓜V_k) ⟶ H^d(X̄ˢ_U, pˢ_U^* 𝓜U_k)` along the
special torsor, with the reverse coefficient map induced by `δ : 𝓜V_k ⟶ Ψ^* 𝓜U_k`. -/
def cmHarrisSpecialNormalStageTrace (degree : ℕ) (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    [Fintype (SmallCMResidualGroup D U V)] (k : ℕᵒᵖ)
    (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
    (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
    (Ψ : MV.model.left ⟶ MU.model.left) [Etale Ψ] [IsFinite Ψ]
    (hΨ : Ψ ≫ MU.model.hom = MV.model.hom)
    (hΨg : MV.genericInclusion ≫ Ψ =
      (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)
    (φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left))
    (hφ : ∀ γ, φ γ ≫ Ψ = Ψ)
    (hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
      (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion)
    (δ : MV.coefficients.obj k ⟶ (inverseImage Ψ Rcoeff).obj (MU.coefficients.obj k)) :
    (cohomology (placeGeometricSpecialFibre v MV.model.hom) Rcoeff degree).obj
        ((inverseImage (placeGeometricSpecialProjection v MV.model.hom) Rcoeff).obj
          (MV.coefficients.obj k)) ⟶
      (cohomology (placeGeometricSpecialFibre v MU.model.hom) Rcoeff degree).obj
        ((inverseImage (placeGeometricSpecialProjection v MU.model.hom) Rcoeff).obj
          (MU.coefficients.obj k)) :=
  stageTrace (specialTorsor) Rcoeff
    (cmHarrisSpecialNormalTorsor_isFiniteGeometricTorsor D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence
      geometry hRigid U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ)
    degree rfl
    ((inverseImage (placeGeometricSpecialProjection v MU.model.hom) Rcoeff).obj
      (MU.coefficients.obj k))
    (squareReverse (modelTorsor) (specialTorsor) Rcoeff
      (placeSpecialAction_square v MU.model.hom (modelTorsor) MV.model.hom hΨ) δ)

/-- **Specialization of the trace of a normal inclusion.** Let `V ≤ U` be a normal inclusion of
levels with models `MU`, `MV` at `v`, let `Ψ : MV ⟶ MU` be a finite étale model of the
inclusion, and let `φ γ` be endomorphisms of `MV` over `Ψ` that model the deck transformations
of `U / V`. Let `δ : 𝓜V_k ⟶ Ψ^* 𝓜U_k` be a map of stage-`k` model coefficients that restricts on
geometric generic fibres, through the generic comparisons of the models, to the geometric
reverse coefficient map of the inclusion. Then the specialization isomorphisms carry `|U / V|`
times the trace `H^d(X̄_V, W_k) ⟶ H^d(X̄_U, W_k)` of the normal inclusion to `|U / V|` times the
trace `cmHarrisSpecialNormalStageTrace` of the torsor of geometric special fibres of the models,
with the reverse coefficient map induced by `δ`. -/
theorem cmHarrisNormalStageTrace_specialization (degree : ℕ) (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    [Fintype (SmallCMResidualGroup D U V)] (e : ℕ)
    (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e) (k : ℕᵒᵖ)
    (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
    (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
    (Ψ : MV.model.left ⟶ MU.model.left) [Etale Ψ] [IsFinite Ψ]
    (hΨ : Ψ ≫ MU.model.hom = MV.model.hom)
    (hΨg : MV.genericInclusion ≫ Ψ =
      (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)
    (φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left))
    (hφ : ∀ γ, φ γ ≫ Ψ = Ψ)
    (hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
      (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion)
    (δ : MV.coefficients.obj k ⟶ (inverseImage Ψ Rcoeff).obj (MU.coefficients.obj k))
    (hδ :
      haveI := cmSchemeTower_map_inclusion_etale D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
        hVU ℓ ρ;
      cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid hVU e e he
          k.unop ≫
        (inverseImage ((geometricGaloisSchemes).map (inclusionArrow hVU e e he k)).unop
          Rcoeff).map
          (geometricModelComparison (πU U) MU.genericInclusion (MU.genericComparison.app k)).hom ≫
        (inverseImageCongr Rcoeff (eπ)).hom.app _ =
      (geometricModelComparison (πU V) MV.genericInclusion (MV.genericComparison.app k)).hom ≫
        squareReverse (modelTorsor) (normalTorsor U V hVU) Rcoeff
          (cmHarrisModelNormal_geometricSquare D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU
            MV Ψ hVU hΨg) δ) :
    Fintype.card (SmallCMResidualGroup D U V) •
        (cmHarrisNormalStageTrace D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid U V hVU e
            he degree k ≫
          (eStage U MU degree).hom.app k) =
      Fintype.card (SmallCMResidualGroup D U V) •
        ((eStage V MV degree).hom.app k ≫
          cmHarrisSpecialNormalStageTrace D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid degree U V
            hVU k MU MV Ψ hΨ hΨg φ hφ hjφ δ) := by
  have := cmSchemeTower_map_inclusion_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid hVU ℓ ρ
  have hconv : cmHarrisNormalStageTrace D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid U V hVU e he
      degree k ≫ (cohomology (Xbar U) Rcoeff degree).map
        (geometricModelComparison (πU U) MU.genericInclusion (MU.genericComparison.app k)).hom =
      (cohomology (Xbar V) Rcoeff degree).map
        (geometricModelComparison (πU V) MV.genericInclusion (MV.genericComparison.app k)).hom ≫
        stageTrace (normalTorsor U V hVU) Rcoeff (normalTorsorProp U V hVU) degree rfl
          ((inverseImage ((πU U) ≫ MU.genericInclusion) Rcoeff).obj (MU.coefficients.obj k))
          (squareReverse (modelTorsor) (normalTorsor U V hVU) Rcoeff
            (cmHarrisModelNormal_geometricSquare D C preservation composition unitCoherence
              associativity comparison symmetry stability square universality dualityNaturality
              polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU
              MV Ψ hVU hΨg) δ) :=
    stageTrace_naturality (normalTorsor U V hVU) Rcoeff (normalTorsorProp U V hVU) degree (eπ)
      _ _ _ _ hδ
  have hmain := placeSpecialization_stageTrace v MU.model.hom (modelTorsor) MV.model.hom hΨ
    (cmHarrisCoefficientModel_geometricPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U MU)
    (normalTorsor U V hVU)
    (cmHarrisCoefficientModel_geometricPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid V MV)
    (cmHarrisModelNormal_geometricSquare D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MU MV Ψ
      hVU hΨg)
    (cmGeometricSchemeTower_map_inclusion_over D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U V hVU)
    (cmHarrisModelNormal_geometricDeckSquare D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V MV hVU φ
      hjφ)
    (cmGeometricNormalDeck_over D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q existence geometry hRigid U V hVU)
    (normalTorsorProp U V hVU)
    (cmHarrisModelNormalTorsor_isFiniteGeometricTorsor D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
      hRigid U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ)
    (cmHarrisCoefficientModel_annihilator_ne_zero D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U MU k)
    (cmHarrisCoefficientModel_annihilator_isUnit D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U MU k)
    (MU.finiteLocallyConstant k) (MU.annihilated k)
    (cmHarrisCoefficientModel_annihilator_ne_zero D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid V MV k)
    (cmHarrisCoefficientModel_annihilator_isUnit D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid V MV k)
    (MV.finiteLocallyConstant k) (MV.annihilated k) degree δ
  delta cmHarrisSpecialNormalStageTrace cmHarrisSpecialNormalTorsor
  rw [cmHarrisCohomologySpecializationNatIso_hom_app,
    cmHarrisCohomologySpecializationNatIso_hom_app, ← Category.assoc, hconv, Category.assoc,
    ← Preadditive.comp_nsmul, hmain, Preadditive.comp_nsmul, Category.assoc]

end Pullback

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
