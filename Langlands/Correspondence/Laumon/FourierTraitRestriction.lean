import Langlands.Correspondence.Laumon.FourierCompactifiedTargetProof
import Langlands.Correspondence.Laumon.EndPointCharts
import Langlands.Correspondence.Laumon.StrictTargetTraitStructure
import Langlands.AlgebraicGeometry.StrictLocalizationWeaklyEtale
import Langlands.Correspondence.Laumon.VanishingCycles
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.WeaklyEtale

/-!
# Restriction of the arithmetic Fourier transform to the target traits

The projection is pulled back first to the henselian trait, then to the chosen strict trait.
The two Cartesian squares of Laumon (2.3.2.1)(iii) and (2.3.3.1)(iii) are obtained by taking
this composite base change. The finite trait uses `x' = a + t`; the trait at infinity uses
`1/x' = t`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Geometry

variable {κ : Type u} [Field κ] {X Y : Scheme.{u}} (p : X ⟶ Y)
  (b : Spec (.of (endRing κ)) ⟶ Y)

/-- The arithmetic model of `p` over the henselian target trait. -/
abbrev fourierTraitProjection : pullback p b ⟶ Spec (.of (endRing κ)) := pullback.snd p b

/-- The proper projection on the strict chart when `p` is proper. -/
abbrev fourierStrictProjection :=
  strictChartStructure (endStrictRingHom κ) (fourierTraitProjection p b)

/-- The restriction map from the chosen strict target into the global target. -/
abbrev fourierStrictTargetMap : endStrictTrait κ ⟶ Y :=
  Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ b

/-- The top arrow of the Cartesian restriction square. -/
abbrev fourierStrictSourceMap : strictChart (endStrictRingHom κ) (fourierTraitProjection p b) ⟶ X :=
  strictChartProjection (endStrictRingHom κ) (fourierTraitProjection p b) ≫ pullback.fst p b

/-- The strict target automorphism fixes the map to the arithmetic target. -/
theorem fourierStrictTargetMap_galois (σ : Gal(endGenericClosure κ/endField κ)) :
    strictTraitGalois σ ≫ fourierStrictTargetMap b = fourierStrictTargetMap b := by
  rw [← Category.assoc, strictTraitGalois_comp σ (strictRingGalois_comp_endStrictRingHom σ)]

/-- The lifted automorphism fixes the map to the arithmetic source. -/
theorem fourierStrictSourceMap_galois (σ : Gal(endGenericClosure κ/endField κ)) :
    strictChartGalois (fourierTraitProjection p b) σ (strictRingGalois_comp_endStrictRingHom σ) ≫
      fourierStrictSourceMap p b = fourierStrictSourceMap p b := by
  rw [← Category.assoc, strictChartGalois_projection σ (strictRingGalois_comp_endStrictRingHom σ)]

/-- Pasting the two inverse images of `p` gives the strict target Cartesian square. -/
private theorem isPullback_fourierStrictRestriction :
    IsPullback (fourierStrictSourceMap p b)
      (strictChartStructure (endStrictRingHom κ) (fourierTraitProjection p b)) p
      (fourierStrictTargetMap b) :=
  (IsPullback.of_hasPullback (fourierTraitProjection p b)
    (Spec.map (CommRingCat.ofHom (endStrictRingHom κ)))).paste_horiz
    (IsPullback.of_hasPullback p b)

/-- The square defining the canonical exchange for restriction to the strict trait. -/
theorem fourierStrictRestrictionSquare :
    CommSq (fourierStrictSourceMap p b)
      (strictChartStructure (endStrictRingHom κ) (fourierTraitProjection p b)) p
      (fourierStrictTargetMap b) :=
  (isPullback_fourierStrictRestriction p b).toCommSq

/-- The restriction of a proper projection to the strict trait is proper. -/
instance [IsProper p] :
    IsProper (strictChartStructure (endStrictRingHom κ) (fourierTraitProjection p b)) :=
  MorphismProperty.of_isPullback (isPullback_fourierStrictRestriction p b) inferInstance

/-- The geometric generic point of the chosen strict target in the separable closure. -/
abbrev fourierStrictGenericPoint (κ : Type u) [Field κ] :
    Spec (.of (endGenericClosure κ)) ⟶ endStrictTrait κ :=
  Spec.map (CommRingCat.ofHom (strictGenericHom κ))

/-- The geometric special point of the strict trait, expressed in the field of constants. -/
abbrev fourierStrictClosedPoint (κ : Type u) [Field κ] :
    Spec (.of (endConstants κ)) ⟶ endStrictTrait κ :=
  Spec.map (CommRingCat.ofHom (strictConstantsResidueEquiv κ).symm.toRingHom) ≫
    strictTraitSpecialPoint κ

/-- The specified strict trait presents the pointed strict localization of the target at
the chosen geometric point over the henselian closed point. -/
def IsPointedFourierStrictTarget [Finite κ] : Prop :=
  let x := fourierStrictClosedPoint κ ≫ fourierStrictTargetMap b
  haveI := isAlgClosed_endConstants κ
  ∃ e : endStrictTrait κ ≅ Scheme.strictLocalization x,
    e.hom ≫ Scheme.strictLocalizationToBase x = fourierStrictTargetMap b ∧
      fourierStrictClosedPoint κ ≫ e.hom =
        Spec.map (Scheme.strictHenselizationEval x)

end Geometry

section FourierGeometry

variable (k : Type u) [Field k]

/-- The proper projection `D × A' → A'` used in the arithmetic Fourier transform. -/
abbrev finiteFourierProjection := (fourierProjectionCompactification k).g

/-- The proper projection `D × D' → D'` of the compactified transform. -/
abbrev infiniteFourierProjection := (Scheme.overProjectiveLineProj (fourierDualCompletion k)).left

/-- The henselian trait of a finite target point with branch `a : κ`, given by `x' ↦ a + t`.
One can take `κ` to be the residue field of any closed point of the affine target. -/
def finiteFourierTargetTrait (κ : Type u) [Field κ] [Algebra k κ] (a : κ) :
    Spec (.of (endRing κ)) ⟶ (fourierLine k).left :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
    ((endConstantHom κ).comp (algebraMap k κ))
    (endConstantHom κ a + endUniformizer κ .dualZero))) ≫ (affineLine.isoSpecPolynomial k).inv

/-- The trait at `∞'` through the chart with parameter `1/x'`. -/
abbrev infiniteFourierTargetTrait : Spec (.of (endRing k)) ⟶ (fourierDualCompletion k).left :=
  endTraitToProjectiveLine k .dualInfinity

/-- The generic point of the strict trait at `∞'` viewed in `A'`, by `x' = t⁻¹`. -/
def infiniteFourierGenericToLine : Spec (.of (endGenericClosure k)) ⟶ (fourierLine k).left :=
  Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k))) ≫
    puncturedEndToLine k .dualInfinity

set_option maxHeartbeats 800000 in
/-- The geometric generic point of the inverse-coordinate chart lies in the affine target. -/
theorem infiniteFourierGenericToLine_comp :
    infiniteFourierGenericToLine k ≫ (fourierDualChart k).left =
      fourierStrictGenericPoint k ≫ fourierStrictTargetMap (infiniteFourierTargetTrait k) := by
  have h := puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity k
  rw [puncturedEndToGm, IsOpenImmersion.lift_fac_assoc] at h
  change (Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k))) ≫
      puncturedEndToLine k .infinity) ≫ ProjectiveLine.affineChart (Spec (.of k)) =
    Spec.map (CommRingCat.ofHom (strictGenericHom k)) ≫
      Spec.map (CommRingCat.ofHom (endStrictRingHom k)) ≫ endTraitToProjectiveLine k .infinity
  rw [Category.assoc, ← h, ← Category.assoc, puncturedEndToTrait,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rfl

/-- The geometric generic action fixes the restriction map to the affine Fourier target. -/
theorem infiniteFourierGenericToLine_galois (σ : Gal(endGenericClosure k/endField k)) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ infiniteFourierGenericToLine k =
      infiniteFourierGenericToLine k := by
  have h : σ.toRingHom.comp (algebraMap (endField k) (endGenericClosure k)) =
      algebraMap (endField k) (endGenericClosure k) := RingHom.ext σ.commutes
  have he :
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k))) =
      Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ puncturedEndToLine k .dualInfinity) he)

end FourierGeometry

section RestrictionMaps

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The arithmetic `B_K[1]` on `D × A'`. -/
abbrev finiteFourierShiftedKernel (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  (shiftFunctor _ (1 : ℤ)).obj ((fourierKernelZeroExtension k ℓ ψ).obj K).obj

/-- The arithmetic `B̄_K[1]` on `D × D'`. -/
abbrev infiniteFourierShiftedKernel (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  (shiftFunctor _ (1 : ℤ)).obj ((extendedFourierKernel k ℓ ψ).obj K).obj

/-- The compactified transform `(Rq̄_* B̄_K)[1]`, with its bounded constructible structure. -/
abbrev compactifiedArithmeticFourier (ψ : AddChar k (PadicAlgCl ℓ)) :=
  extendedFourierKernel k ℓ ψ ⋙ boundedConstructibleLowerStarOfIsProper ℓ
    (Scheme.overProjectiveLineProj (fourierDualCompletion k)) ⋙ shiftFunctor _ (1 : ℤ)

/-- The realization of the arithmetic Fourier transform as an ambient shifted pushforward. -/
private def finiteFourierPushforwardIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj ≅
      (shiftFunctor _ (1 : ℤ)).obj (R((finiteFourierProjection k)_*⟦Λ⟧).obj
        ((fourierKernelZeroExtension k ℓ ψ).obj K).obj) :=
  ((boundedConstructible _).ι.commShiftIso (1 : ℤ)).app
    ((boundedConstructibleLowerStarOfIsProper ℓ
      ((fourierProjectionCompactification k).overG (f := fourierSecondProjection k))).obj
        ((fourierKernelZeroExtension k ℓ ψ).obj K)) ≪≫
  (shiftFunctor _ (1 : ℤ)).mapIso
    ((boundedConstructibleLowerStarOfIsProperCompatibility ℓ
      ((fourierProjectionCompactification k).overG (f := fourierSecondProjection k))).app
        ((fourierKernelZeroExtension k ℓ ψ).obj K))

/-- The realization of the compactified transform as an ambient shifted pushforward. -/
private def infiniteFourierPushforwardIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    ((compactifiedArithmeticFourier ℓ ψ).obj K).obj ≅
      (shiftFunctor _ (1 : ℤ)).obj (R((infiniteFourierProjection k)_*⟦Λ⟧).obj
        ((extendedFourierKernel k ℓ ψ).obj K).obj) :=
  ((boundedConstructible _).ι.commShiftIso (1 : ℤ)).app
    ((boundedConstructibleLowerStarOfIsProper ℓ
      (Scheme.overProjectiveLineProj (fourierDualCompletion k))).obj
        ((extendedFourierKernel k ℓ ψ).obj K)) ≪≫
  (shiftFunctor _ (1 : ℤ)).mapIso
    ((boundedConstructibleLowerStarOfIsProperCompatibility ℓ
      (Scheme.overProjectiveLineProj (fourierDualCompletion k))).app
        ((extendedFourierKernel k ℓ ψ).obj K))

/-- Weakly étale exchange on the finite chart. The shift is commuted with the global
pushforward before applying the canonical base change map. -/
def finiteFourierTraitRestrictionMap (ψ : AddChar k (PadicAlgCl ℓ))
    (κ : Type u) [Field κ] [Algebra k κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  let p := finiteFourierProjection k
  let b := finiteFourierTargetTrait k κ a
  (L((fourierStrictTargetMap b)^*⟦Λ⟧)).map (finiteFourierPushforwardIso ℓ ψ K).hom ≫
  (L((fourierStrictTargetMap b)^*⟦Λ⟧)).map
      (((R((p)_*⟦Λ⟧)).commShiftIso (1 : ℤ)).inv.app
        (((fourierKernelZeroExtension k ℓ ψ).obj K).obj)) ≫
    (baseChangeMap Λ (fourierStrictRestrictionSquare p b)).app (finiteFourierShiftedKernel ℓ ψ K)

/-- Weakly étale exchange on the infinity chart, with the same shift convention. -/
def infiniteFourierTraitRestrictionMap (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  let p := infiniteFourierProjection k
  let b := infiniteFourierTargetTrait k
  (L((fourierStrictTargetMap b)^*⟦Λ⟧)).map (infiniteFourierPushforwardIso ℓ ψ K).hom ≫
  (L((fourierStrictTargetMap b)^*⟦Λ⟧)).map
      (((R((p)_*⟦Λ⟧)).commShiftIso (1 : ℤ)).inv.app
        (((extendedFourierKernel k ℓ ψ).obj K).obj)) ≫
    (baseChangeMap Λ (fourierStrictRestrictionSquare p b)).app (infiniteFourierShiftedKernel ℓ ψ K)

/-- The geometric generic restriction of the compactified transform is that of the
arithmetic Fourier transform, via the affine open in the dual projective line. -/
def infiniteFourierGenericRestrictionIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    L((fourierStrictGenericPoint k)^*⟦Λ⟧).obj
      (L((fourierStrictTargetMap (infiniteFourierTargetTrait k))^*⟦Λ⟧).obj
        ((compactifiedArithmeticFourier ℓ ψ).obj K).obj) ≅
    L((infiniteFourierGenericToLine k)^*⟦Λ⟧).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj :=
  ((leftDerivedUpperStarCompOfEq Λ (infiniteFourierGenericToLine_comp k).symm).symm.app
    ((compactifiedArithmeticFourier ℓ ψ).obj K).obj) ≪≫
  ((leftDerivedUpperStarComp Λ (infiniteFourierGenericToLine k) (fourierDualChart k).left).app
    ((compactifiedArithmeticFourier ℓ ψ).obj K).obj) ≪≫
  L((infiniteFourierGenericToLine k)^*⟦Λ⟧).mapIso
    (((boundedConstructibleUpperStarCompatibility Λ ℓ (fourierDualChart k)).symm.app
        ((compactifiedArithmeticFourier ℓ ψ).obj K)) ≪≫
      (boundedConstructible _).ι.mapIso ((extendedFourierKernelRestrictionIso k ℓ ψ).app K))

/-- The canonical generic comparison from the affine Fourier transform to the strict
pushforward of the shifted kernel at infinity. -/
def infiniteFourierGenericRestrictionMap (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  (infiniteFourierGenericRestrictionIso ℓ ψ K).inv ≫
    L((fourierStrictGenericPoint k)^*⟦Λ⟧).map (infiniteFourierTraitRestrictionMap ℓ ψ K)

end RestrictionMaps

section Coherence

variable {κ : Type u} [Field κ] {X Y : Scheme.{u}} (p : X ⟶ Y)
  (b : Spec (.of (endRing κ)) ⟶ Y)

local notation "D(" Z ";" Λ ")" => DerivedCategory
  (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab) (condensedRingObj Λ Z))
local notation "g" => fourierStrictTargetMap b
local notation "g'" => fourierStrictSourceMap p b
local notation "q" => fourierStrictProjection p b
local notation "ι" => endStrictRingHom κ
local notation "f" => fourierTraitProjection p b

/-- Weakly étale base change on the strict chart, before specifying the input complex. -/
def IsFourierStrictExchange : Prop :=
  WeaklyEtale g ∧ WeaklyEtale g' ∧
    ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ],
      IsIso (baseChangeMap Λ (fourierStrictRestrictionSquare p b))

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']

/-- The square for lifting the trait automorphism to the product with the source. -/
private theorem fourierStrictGaloisSquare (σ : Gal(endGenericClosure κ/endField κ)) :
    CommSq (strictChartGalois f σ (strictRingGalois_comp_endStrictRingHom σ)) q q
      (strictTraitGalois σ) :=
  ⟨pullback.lift_snd _ _ _⟩

/-- The automorphism of the strict trait and the geometric generic action commute with the
chosen geometric generic point. -/
theorem fourierStrictGenericPoint_galois (σ : Gal(endGenericClosure κ/endField κ)) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ fourierStrictGenericPoint κ =
      fourierStrictGenericPoint κ ≫ strictTraitGalois σ := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The exchange square intertwines the actions descended from the arithmetic source and target. -/
def IsFourierStrictExchangeEquivariant (B : D(X; Λ))
    (σ : Gal(endGenericClosure κ/endField κ)) : Prop :=
  let e := (baseChangeMap Λ (fourierStrictRestrictionSquare p b)).app B
  let s := strictTraitGalois σ
  L((s)^*⟦Λ⟧).map e ≫
      (baseChangeMap Λ (fourierStrictGaloisSquare p b σ)).app (L((g')^*⟦Λ⟧).obj B) ≫
      R((q)_*⟦Λ⟧).map
        ((leftDerivedUpperStarCompOfEq Λ (fourierStrictSourceMap_galois p b σ)).inv.app B) =
    (leftDerivedUpperStarCompOfEq Λ (fourierStrictTargetMap_galois b σ)).inv.app
      (R((p)_*⟦Λ⟧).obj B) ≫ e

/-- Scalar extension commutes with the canonical exchange via the pushforward mates and
the pullback comparisons. This equation applies before any pushforward mate is inverted. -/
def IsFourierStrictExchangeCoefficientCompatible (α : Λ ⟶ Λ') [IsMonHom α]
    (B : D(X; Λ)) : Prop :=
  (L(Mod.extendScalars (coefficientMap α (endStrictTrait κ)))).map
        ((baseChangeMap Λ (fourierStrictRestrictionSquare p b)).app B) ≫
      (derivedUpperStarExtendScalarsPushHom α q).app (L((g')^*⟦Λ⟧).obj B) ≫
      R((q)_*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsIso α g').hom.app B) =
    (derivedUpperStarExtendScalarsIso α g).hom.app (R((p)_*⟦Λ⟧).obj B) ≫
      L((g)^*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsPushHom α p).app B) ≫
      (baseChangeMap Λ' (fourierStrictRestrictionSquare p b)).app
        ((L(Mod.extendScalars (coefficientMap α X))).obj B)

variable (κ) in
/-- The nearby-cycles model on the strict target with the chosen geometric generic point. -/
abbrev fourierTargetNearbyModel :=
  selfNearbyModel (fourierStrictGenericPoint κ) (strictTraitSpecialPoint κ)

/-- The action on the three spaces of the strict target model. -/
def fourierTargetNearbyModelGalois (σ : Gal(endGenericClosure κ/endField κ)) :
    (fourierTargetNearbyModel κ).Hom (fourierTargetNearbyModel κ) (strictTraitGalois σ)
      (Spec.map (CommRingCat.ofHom
        (strictResidueGalois σ : strictResidueRing κ →+* strictResidueRing κ))) where
  total := strictTraitGalois σ
  generic := Spec.map (CommRingCat.ofHom σ.toRingHom)
  comm_j := fourierStrictGenericPoint_galois σ
  comm_ε := fourierStrictGenericPoint_galois σ
  comm_i := (strictTraitSpecialPoint_galois σ).symm

/-- The geometric specialization arrows of the two strict target complexes correspond. -/
def IsFourierTargetSpecializationCompatible {C C' : D(endStrictTrait κ; Λ)}
    (e : C ⟶ C') : Prop :=
  let j := fourierStrictGenericPoint κ
  let i := strictTraitSpecialPoint κ
  selfModelSpecialization Λ j i C ≫ ((fourierTargetNearbyModel κ).nearbyCycles Λ).map e =
    L((i)^*⟦Λ⟧).map e ≫ selfModelSpecialization Λ j i C'

/-- The specialization of a strict target complex commutes with the maps on the geometric
fibres from an arithmetic action on that complex. -/
def IsFourierTargetSpecializationEquivariant (C : D(endStrictTrait κ; Λ))
    (σ : Gal(endGenericClosure κ/endField κ))
    (d : L((strictTraitGalois σ)^*⟦Λ⟧).obj C ⟶ C) : Prop :=
  let j := fourierStrictGenericPoint κ
  let i := strictTraitSpecialPoint κ
  let s₀ := Spec.map (CommRingCat.ofHom
    (strictResidueGalois σ : strictResidueRing κ →+* strictResidueRing κ))
  let M := fourierTargetNearbyModel κ
  let φ := fourierTargetNearbyModelGalois σ
  let sq : CommSq i s₀ (strictTraitGalois σ) i := ⟨strictTraitSpecialPoint_galois σ⟩
  L((s₀)^*⟦Λ⟧).map (selfModelSpecialization Λ j i C) ≫
      (φ.pullbackExchange Λ).app C ≫ (M.nearbyCycles Λ).map d =
    (pullbackSquareComparison Λ sq).hom.app C ≫ L((i)^*⟦Λ⟧).map d ≫
      selfModelSpecialization Λ j i C

/-- Compatibility of the canonical exchange with the arithmetic action and scalar extension. -/
def IsFourierStrictExchangeCoherent : Prop :=
  ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (B : D(X; Λ)),
    (∀ σ,
      IsFourierStrictExchangeEquivariant p b B σ ∧
        IsFourierTargetSpecializationEquivariant (Λ := Λ) _ σ
          ((leftDerivedUpperStarCompOfEq Λ (fourierStrictTargetMap_galois b σ)).inv.app
            (R((p)_*⟦Λ⟧).obj B)) ∧
        IsFourierTargetSpecializationEquivariant (Λ := Λ) _ σ
          ((baseChangeMap Λ (fourierStrictGaloisSquare p b σ)).app (L((g')^*⟦Λ⟧).obj B) ≫
            R((q)_*⟦Λ⟧).map
              ((leftDerivedUpperStarCompOfEq Λ (fourierStrictSourceMap_galois p b σ)).inv.app B))) ∧
    IsFourierTargetSpecializationCompatible (κ := κ) (Λ := Λ)
      ((baseChangeMap Λ (fourierStrictRestrictionSquare p b)).app B) ∧
    ∀ (Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ'] [IsCommMonObj Λ']
      (α : Λ ⟶ Λ') [IsMonHom α], IsFourierStrictExchangeCoefficientCompatible p b α B

end Coherence

/-- The generic comparison at infinity carries the Galois action on the restriction of the
compactified transform to the action on the restriction of the affine transform. -/
def IsInfiniteFourierGenericRestrictionEquivariant
    {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (σ : Gal(endGenericClosure k/endField k)) : Prop :=
  let Λ := Profinite.padicAlgClRingObj ℓ
  let b := infiniteFourierTargetTrait k
  let g := fourierStrictTargetMap b
  let j := fourierStrictGenericPoint k
  let τ := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let C := ((compactifiedArithmeticFourier ℓ ψ).obj K).obj
  let M := ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj
  let e := (infiniteFourierGenericRestrictionIso ℓ ψ K).hom
  let sq : CommSq j τ (strictTraitGalois σ) j := ⟨(fourierStrictGenericPoint_galois σ).symm⟩
  L((τ)^*⟦Λ⟧).map e ≫
      (leftDerivedUpperStarCompOfEq Λ (infiniteFourierGenericToLine_galois k σ)).inv.app M =
    (pullbackSquareComparison Λ sq).hom.app (L((g)^*⟦Λ⟧).obj C) ≫
      L((j)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ
        (fourierStrictTargetMap_galois b σ)).inv.app C) ≫ e

/-- The canonical Cartesian restrictions of Laumon's transform to finite strict target traits
and to the one at infinity, with the geometric specialization and descent identifications.
At infinity the resulting generic restriction is the restriction of the affine transform. -/
def ArithmeticFourierTraitRestrictionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)),
    (∀ (κ : Type u) [Field κ] [Algebra k κ] [Finite κ] (a : κ),
      let p := finiteFourierProjection k
      let b := finiteFourierTargetTrait k κ a
      IsPointedFourierStrictTarget b ∧ IsFourierStrictExchange p b ∧
        IsFourierStrictExchangeCoherent p b ∧
        ∀ K, IsIso (finiteFourierTraitRestrictionMap ℓ ψ κ a K) ∧
          IsFourierTargetSpecializationCompatible (κ := κ) (Λ := Profinite.padicAlgClRingObj ℓ)
            (finiteFourierTraitRestrictionMap ℓ ψ κ a K)) ∧
    (let p := infiniteFourierProjection k
     let b := infiniteFourierTargetTrait k
     IsPointedFourierStrictTarget b ∧ IsFourierStrictExchange p b ∧
       IsFourierStrictExchangeCoherent p b ∧
       ∀ K, IsIso (infiniteFourierTraitRestrictionMap ℓ ψ K) ∧
         IsIso (infiniteFourierGenericRestrictionMap ℓ ψ K) ∧
         IsFourierTargetSpecializationCompatible (κ := k) (Λ := Profinite.padicAlgClRingObj ℓ)
           (infiniteFourierTraitRestrictionMap ℓ ψ K) ∧
         ∀ σ, IsInfiniteFourierGenericRestrictionEquivariant ℓ ψ K σ)

end Langlands.Henniart.Laumon
