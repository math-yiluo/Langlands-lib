import Langlands.Correspondence.Laumon.FourierKernelConvolution
import Langlands.Correspondence.Laumon.TameInfinityChartOpen

/-!
# Coordinates of the two kernels on the geometric generic overlap

On the geometric generic fibre of the open `t ≠ 0` of the tame chart, the two source and
target coordinates of the original affine Fourier plane are `x = t⁻¹` and `x' = (t')⁻¹`.
The map to the tame chart factors through `tt' ≠ 0`, and the map to the compactified Fourier
plane factors through the affine plane. These factorizations identify the two Kummer maps
and the two Artin–Schreier functions after inversion of the affine source coordinate.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

local notation "rS" => endTrait k FourierEnd.dualInfinity
local notation "η" => puncturedEnd k FourierEnd.dualInfinity
local notation "jη" => puncturedEndToTrait k FourierEnd.dualInfinity
local notation "K₀" => Spec (CommRingCat.of k)
local notation "rι" => endStrictRingHom k
local notation "p" => tameInfinityProjection k
local notation "p∞" => infiniteFourierProjection k
local notation "b∞" => infiniteFourierTargetTrait k
local notation "q" => fourierTraitProjection p∞ b∞
local notation "U" => tameInfinityPuncturedOpen k
local notation "uT" => Scheme.Opens.ι U
local notation "pU" => uT ≫ p
local notation "m" => uT ≫ tameInfinityToInfiniteChart k
local notation "R" => endGenericClosure k
local notation "T" => AffineSpace.coord rS PUnit.unit
local notation "T'" => tameInfinityUniformizerSection k
local notation "j₁" => Compactification.i (fourierProjectionCompactification k)
local notation "j₂" => Over.Hom.left (fourierCompletionChart k)
local notation "jₐ" => Scheme.Opens.ι (gmOpen k)
local notation "cₐ" => ProjectiveLine.affineChart K₀
local notation "a₀" => affineLine k ↘ K₀
local notation "M" => traitNearbyModel rι pU
local notation "Z" => traitNearbyGeneric rι pU
local notation "tKernel" => tameInfinityKernelOpen k

/-- The arithmetic projection of the geometric generic fibre of the punctured tame chart. -/
abbrev tameInfinityPuncturedGeometricToOpen : Z ⟶ (U).toScheme :=
  (M).ε ≫ strictChartProjection rι pU

private abbrev geometricToTrait : Z ⟶ rS := tameInfinityPuncturedGeometricToOpen k ≫ pU

/-- The projection of the geometric generic fibre of the punctured chart to the tame chart. -/
abbrev tameInfinityPuncturedGeometricToChart : Z ⟶ tameInfinityChart k :=
  tameInfinityPuncturedGeometricToOpen k ≫ uT

private abbrev genericToUnramified : Spec (.of R) ⟶ Spec (.of (endUnramifiedField k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) R))

private abbrev geometricToEta : Z ⟶ η :=
  pullback.snd (strictChartGenericPoint rι pU) (genericToUnramified k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (endField k) R))

private theorem geometricToTrait_eq : geometricToTrait k = geometricToEta k ≫ jη := by
  change ((pullback.fst (strictChartGenericPoint rι pU) (genericToUnramified k) ≫
    pullback.fst (strictChartStructure rι pU) (strictTraitGenericPoint k)) ≫
    pullback.fst pU (Spec.map (CommRingCat.ofHom rι))) ≫ pU = _
  simp only [Category.assoc]
  rw [pullback.condition (f := pU) (g := Spec.map (CommRingCat.ofHom rι)),
    pullback.condition_assoc (f := strictChartStructure rι pU) (g := strictTraitGenericPoint k),
    pullback.condition_assoc (f := strictChartGenericPoint rι pU) (g := genericToUnramified k)]
  simp only [strictTraitGenericPoint, genericToUnramified, puncturedEndToTrait, ← Spec.map_comp]
  rfl

/-- The map with coordinate `x = 1/t` from the geometric generic fibre of the punctured chart
to the punctured affine source line. The Kummer map with coordinate `t` is obtained by
composing with inversion. -/
abbrev tameInfinityPuncturedGeometricToSourceGm : Z ⟶ gmOpen k :=
  tameInfinityPuncturedGeometricToOpen k ≫ tameInfinityPuncturedToGm k

private abbrev geometricToSourceLine : Z ⟶ affineLine k :=
  tameInfinityPuncturedGeometricToSourceGm k ≫ jₐ

private abbrev geometricToTargetLine : Z ⟶ affineLine k :=
  geometricToEta k ≫ puncturedEndToLine k .dualInfinity

private theorem puncturedToGm_comp_line :
    tameInfinityPuncturedToGm k ≫ jₐ ≫ a₀ = pU ≫ endTraitBase k :=
  gmUnitHom_comp_gmStructure _ _ _

private theorem geometricToSourceLine_over : geometricToSourceLine k ≫ a₀ =
    geometricToTrait k ≫ endTraitBase k := by
  simp only [geometricToSourceLine, tameInfinityPuncturedGeometricToSourceGm, geometricToTrait,
    Category.assoc, puncturedToGm_comp_line]

private theorem geometricToTargetLine_over : geometricToTargetLine k ≫ a₀ =
    geometricToTrait k ≫ endTraitBase k := by
  rw [geometricToTargetLine, Category.assoc, puncturedEndToLine_over, ← Category.assoc,
    ← geometricToTrait_eq]

/-- The geometric generic fibre of the punctured chart maps to the affine Fourier plane via
`x = 1/t` and `x' = 1/t'`. -/
def tameInfinityPuncturedGeometricToPlane : Z ⟶ (fourierPlane k).left :=
  pullback.lift (geometricToSourceLine k) (geometricToTargetLine k)
    ((geometricToSourceLine_over k).trans (geometricToTargetLine_over k).symm)

/-- The first coordinate of the map to the Fourier plane factors through the multiplicative
source line. -/
theorem tameInfinityPuncturedGeometricToPlane_fst :
    tameInfinityPuncturedGeometricToPlane k ≫ (fourierFirstProjection k).left =
      tameInfinityPuncturedGeometricToSourceGm k ≫ jₐ := pullback.lift_fst _ _ _

private theorem geometricToPlane_fst' :
    tameInfinityPuncturedGeometricToPlane k ≫ affinePlane.fst k = geometricToSourceLine k :=
  pullback.lift_fst _ _ _

private theorem geometricToPlane_snd' :
    tameInfinityPuncturedGeometricToPlane k ≫ affinePlane.snd k = geometricToTargetLine k :=
  pullback.lift_snd _ _ _

/-- The affine-plane map preserves the projection to the constant field. -/
theorem tameInfinityPuncturedGeometricToPlane_over :
    tameInfinityPuncturedGeometricToPlane k ≫ (fourierPlane k).hom =
      tameInfinityPuncturedGeometricToChart k ≫ p ≫ endTraitBase k := by
  have hover : affinePlane.fst k ≫ a₀ = (fourierPlane k).hom :=
    (inferInstance : (affinePlane.fst k).IsOver (Spec (.of k))).comp_over
  refine (congrArg (tameInfinityPuncturedGeometricToPlane k ≫ ·) hover.symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ a₀) (geometricToPlane_fst' k)).trans <|
      (geometricToSourceLine_over k).trans ?_
  simp only [geometricToTrait, tameInfinityPuncturedGeometricToChart, Category.assoc]

private theorem geometricToPlane_snd :
    tameInfinityPuncturedGeometricToPlane k ≫ (fourierSecondProjection k).left =
      geometricToTargetLine k := pullback.lift_snd _ _ _

private theorem planeChart_comp_source :
    (j₁ ≫ j₂) ≫ ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom =
      affinePlane.fst k ≫ cₐ := by
  have h : ((fourierPlaneIsoRelativeLine k).hom ≫ ProjectiveLine.affineChart (affineLine k)) ≫
      ProjectiveSpace.map (ULift.{u} (Fin 2)) cₐ ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) ((ProjectiveLine K₀ ↘ K₀) ≫ 𝟙 K₀) =
      affinePlane.fst k ≫ cₐ := by
    rw [← ProjectiveSpace.map_comp, Category.comp_id, ProjectiveLine.affineChart_over,
      Category.assoc, ← (affineTraceChart_isPullback a₀).w, ← Category.assoc]
    exact congrArg (· ≫ cₐ)
      (IsPullback.isoPullback_inv_fst (AffineSpace.isPullback_map (n := PUnit) a₀))
  exact (Category.assoc _ _ _).trans h

private theorem planeChart_comp_target :
    (j₁ ≫ j₂) ≫ p∞ = affinePlane.snd k ≫ cₐ := by
  have h : ((fourierPlaneIsoRelativeLine k).hom ≫ ProjectiveLine.affineChart (affineLine k)) ≫
      ProjectiveSpace.map (ULift.{u} (Fin 2)) cₐ ≫
        (ProjectiveLine (ProjectiveLine K₀) ↘ ProjectiveLine K₀) =
      affinePlane.snd k ≫ cₐ := by
    rw [ProjectiveSpace.map_over, ← Category.assoc]
    exact congrArg (· ≫ cₐ) (fourierProjectionCompactification k).comm.symm
  exact (Category.assoc _ _ _).trans h

private theorem puncturedEndToLine_comp_affineChart :
    puncturedEndToLine k .dualInfinity ≫ cₐ = jη ≫ b∞ := by
  have h := puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity k
  rw [puncturedEndToGm, IsOpenImmersion.lift_fac_assoc] at h
  exact h.symm

private theorem geometricToTargetLine_comp_chart :
    geometricToTargetLine k ≫ cₐ = geometricToTrait k ≫ b∞ :=
  (Category.assoc _ _ _).trans <|
    (congrArg (geometricToEta k ≫ ·) (puncturedEndToLine_comp_affineChart k)).trans <|
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b∞) (geometricToTrait_eq k).symm)

/-- The map to the affine plane followed by its inclusion is the projection to the
compactified Fourier plane. -/
theorem tameInfinityPuncturedGeometricToPlane_comp :
    tameInfinityPuncturedGeometricToPlane k ≫ (j₁ ≫ j₂) =
      (tameInfinityPuncturedGeometricToOpen k ≫ m) ≫ pullback.fst p∞ b∞ := by
  refine (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom).hom_ext
    ?_ ?_
  · have hL : tameInfinityPuncturedGeometricToPlane k ≫ (j₁ ≫ j₂) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom =
          tameInfinityPuncturedGeometricToOpen k ≫ tameInfinityPuncturedToGm k ≫ jₐ ≫ cₐ :=
      (congrArg (tameInfinityPuncturedGeometricToPlane k ≫ ·) (planeChart_comp_source k)).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ cₐ) (geometricToPlane_fst' k)).trans
          (by simp only [geometricToSourceLine, tameInfinityPuncturedGeometricToSourceGm,
            Category.assoc])
    have hR : ((tameInfinityPuncturedGeometricToOpen k ≫ m) ≫ pullback.fst p∞ b∞) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (fourierDualCompletion k).hom =
          tameInfinityPuncturedGeometricToOpen k ≫ tameInfinityPuncturedToGm k ≫ jₐ ≫ cₐ :=
      (Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <|
        congrArg (tameInfinityPuncturedGeometricToOpen k ≫ ·)
          (tameInfinityPuncturedToInfiniteChart_source k)
    exact (Category.assoc _ _ _).trans (hL.trans hR.symm)
  · have hL : tameInfinityPuncturedGeometricToPlane k ≫ (j₁ ≫ j₂) ≫ p∞ =
        geometricToTrait k ≫ b∞ :=
      (congrArg (tameInfinityPuncturedGeometricToPlane k ≫ ·) (planeChart_comp_target k)).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ cₐ) (geometricToPlane_snd' k)).trans
          (geometricToTargetLine_comp_chart k)
    have hc : m ≫ pullback.snd p∞ b∞ = pU := tameInfinityPuncturedToInfiniteChart_over k
    have hR : ((tameInfinityPuncturedGeometricToOpen k ≫ m) ≫ pullback.fst p∞ b∞) ≫ p∞ =
        geometricToTrait k ≫ b∞ :=
      (Category.assoc _ _ _).trans <|
        (congrArg ((tameInfinityPuncturedGeometricToOpen k ≫ m) ≫ ·) pullback.condition).trans <|
          (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ b∞) <|
            (Category.assoc _ _ _).trans (congrArg (tameInfinityPuncturedGeometricToOpen k ≫ ·) hc)
    exact (Category.assoc _ _ _).trans (hL.trans hR.symm)

/-- The product defining the open from which the tame kernel is extended. -/
abbrev tameInfinityProductCoordinate : Γ(tameInfinityChart k, ⊤) := T * (p).appTop T'

private theorem kernelOpen_productUnit :
    IsUnit ((tKernel).ι.appTop (tameInfinityProductCoordinate k)) := by
  apply Scheme.isUnit_of_basicOpen_eq_top
  rw [← Scheme.preimage_basicOpen_top]
  exact (tKernel).ι_preimage_self

private theorem kernelOpen_sourceUnit : IsUnit ((tKernel).ι.appTop T) := by
  have h := kernelOpen_productUnit k
  rw [tameInfinityProductCoordinate, map_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- The map to the punctured line used in the Kummer factor of the tame kernel. -/
abbrev tameInfinityKernelOpenToGm : (tKernel).toScheme ⟶ gmOpen k :=
  gmUnitHom k ((tKernel).ι ≫ p ≫ endTraitBase k) ((tKernel).ι.appTop T) (kernelOpen_sourceUnit k)

/-- The inverse product used in the Artin–Schreier factor of the tame kernel. -/
abbrev tameInfinityKernelArtinSchreierFunction : Γ((tKernel).toScheme, ⊤) :=
  ↑((kernelOpen_productUnit k).unit⁻¹)

private theorem geometricToChart_appTop_t :
    (tameInfinityPuncturedGeometricToChart k).appTop T =
      (tameInfinityPuncturedGeometricToOpen k).appTop (↑(tameInfinitySourceUnit k)) := by
  rw [tameInfinityPuncturedGeometricToChart, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rfl

private theorem geometricToChart_appTop_tPrime :
    (tameInfinityPuncturedGeometricToChart k).appTop ((p).appTop T') =
      (geometricToEta k).appTop ((jη).appTop T') := by
  have h : tameInfinityPuncturedGeometricToChart k ≫ p = geometricToEta k ≫ jη :=
    (Category.assoc _ _ _).trans (geometricToTrait_eq k)
  have h' := congrArg (fun f : Z ⟶ rS ↦ f.appTop T') h
  rw [Scheme.Hom.comp_appTop (tameInfinityPuncturedGeometricToChart k) p,
    Scheme.Hom.comp_appTop (geometricToEta k) jη,
    CommRingCat.comp_apply, CommRingCat.comp_apply] at h'
  exact h'

private theorem geometricToChart_productUnit : IsUnit
    ((tameInfinityPuncturedGeometricToChart k).appTop (tameInfinityProductCoordinate k)) := by
  rw [tameInfinityProductCoordinate, map_mul, geometricToChart_appTop_t,
    geometricToChart_appTop_tPrime]
  exact ((Units.isUnit (tameInfinitySourceUnit k)).map
      (tameInfinityPuncturedGeometricToOpen k).appTop.hom).mul
    ((isUnit_tameInfinityUniformizerSection_on_generic k).map (geometricToEta k).appTop.hom)

/-- The geometric generic fibre of the punctured chart maps to `tt' ≠ 0`. -/
def tameInfinityPuncturedGeometricToKernelOpen : Z ⟶ (tKernel).toScheme :=
  IsOpenImmersion.lift (tKernel).ι (tameInfinityPuncturedGeometricToChart k) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change z ∈ (tameInfinityPuncturedGeometricToChart k) ⁻¹ᵁ
      (tameInfinityChart k).basicOpen (tameInfinityProductCoordinate k)
    rw [Scheme.preimage_basicOpen_top,
      Scheme.basicOpen_of_isUnit _ (geometricToChart_productUnit k)]
    trivial)

/-- The map to the support of the tame kernel lifts the projection to the tame chart. -/
theorem tameInfinityPuncturedGeometricToKernelOpen_comp :
    tameInfinityPuncturedGeometricToKernelOpen k ≫ (tKernel).ι =
      tameInfinityPuncturedGeometricToChart k :=
  IsOpenImmersion.lift_fac _ _ _

/-- The map to the open supporting the tame kernel preserves the constant field. -/
theorem tameInfinityPuncturedGeometricToKernelOpen_over :
    tameInfinityPuncturedGeometricToKernelOpen k ≫ (tKernel).ι ≫ p ≫ endTraitBase k =
      tameInfinityPuncturedGeometricToChart k ≫ p ≫ endTraitBase k := by
  rw [← Category.assoc, tameInfinityPuncturedGeometricToKernelOpen_comp]

/-- Inverting the affine source coordinate recovers the Kummer coordinate `t`. -/
theorem tameInfinityPuncturedGeometricToKernelOpen_comp_gm :
    tameInfinityPuncturedGeometricToKernelOpen k ≫ tameInfinityKernelOpenToGm k =
      tameInfinityPuncturedGeometricToSourceGm k ≫ gmCoordinateInversion k := by
  rw [tameInfinityPuncturedGeometricToSourceGm, Category.assoc,
    tameInfinityPuncturedToGm_comp_inversion]
  apply gm_hom_ext
  · simp only [Category.assoc, tameInfinityKernelOpenToGm, gmUnitHom_comp_gmStructure]
    rw [← Category.assoc (tameInfinityPuncturedGeometricToKernelOpen k) (tKernel).ι,
      tameInfinityPuncturedGeometricToKernelOpen_comp]
    simp only [tameInfinityPuncturedGeometricToChart, Category.assoc]
  · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, tameInfinityKernelOpenToGm,
      gmUnitHom_appTop_gmCoordinate]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      tameInfinityPuncturedGeometricToKernelOpen_comp, geometricToChart_appTop_t]

private theorem sourceCoordinate_mul_t :
    (geometricToSourceLine k).appTop (lineCoordinate k) *
      (tameInfinityPuncturedGeometricToChart k).appTop T = 1 := by
  rw [geometricToSourceLine, Category.assoc, geometricToChart_appTop_t,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← map_mul]
  have he : (tameInfinityPuncturedToGm k ≫ jₐ).appTop (lineCoordinate k) =
      (↑((tameInfinitySourceUnit k)⁻¹) : Γ((U).toScheme, ⊤)) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← gmCoordinate,
      tameInfinityPuncturedToGm, gmUnitHom_appTop_gmCoordinate]
  rw [he, Units.inv_mul, map_one]

private theorem targetLineCoordinate :
    (puncturedEndToLine k .dualInfinity).appTop (lineCoordinate k) =
    (Scheme.ΓSpecIso (.of (endField k))).inv (endLineCoordinate k .dualInfinity) := by
  have h := puncturedEndToGm_appTop_gmCoordinate k .dualInfinity
  rw [gmCoordinate, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    puncturedEndToGm, IsOpenImmersion.lift_fac] at h
  exact h

private theorem endLineCoordinate_dualInfinity_mul :
    endLineCoordinate k .dualInfinity *
      ((endUniformizer k .dualInfinity : endRing k) : endField k) = 1 := by
  have h : endLineCoordinate k .dualInfinity =
      ((endUniformizer k .dualInfinity : endRing k) : endField k)⁻¹ :=
    zpow_neg_one _
  rw [h]
  exact inv_mul_cancel₀ (endUniformizer_coe_ne_zero k .dualInfinity)

private theorem targetCoordinate_mul_tPrime :
    (geometricToTargetLine k).appTop (lineCoordinate k) *
      (tameInfinityPuncturedGeometricToChart k).appTop ((p).appTop T') = 1 := by
  have e1 : (geometricToTargetLine k).appTop (lineCoordinate k) =
      (geometricToEta k).appTop
        ((Scheme.ΓSpecIso (.of (endField k))).inv (endLineCoordinate k .dualInfinity)) := by
    rw [Scheme.Hom.comp_appTop (geometricToEta k) (puncturedEndToLine k .dualInfinity),
      CommRingCat.comp_apply, targetLineCoordinate]
  rw [e1, geometricToChart_appTop_tPrime, tameInfinityUniformizerSection_pullback, ← map_mul,
    ← map_mul, endLineCoordinate_dualInfinity_mul, map_one, map_one]

/-- The algebra behind the pairing identity, for arbitrary schemes: if two coordinate pullbacks
are inverse to the pullbacks of `a` and `b`, then their product is the pullback of `(ab)⁻¹`. -/
private theorem appTop_pairing_of_inverses {Y₁ P₁ C₁ K₁ L₁ : Scheme.{u}} (toP : Y₁ ⟶ P₁)
    (toC : Y₁ ⟶ C₁) (toK : Y₁ ⟶ K₁) (ι : K₁ ⟶ C₁) (hK : toK ≫ ι = toC) (f₁ f₂ : P₁ ⟶ L₁)
    (gs gt : Y₁ ⟶ L₁) (h₁ : toP ≫ f₁ = gs) (h₂ : toP ≫ f₂ = gt) (c : Γ(L₁, ⊤)) (a b : Γ(C₁, ⊤))
    (hs : gs.appTop c * toC.appTop a = 1) (ht : gt.appTop c * toC.appTop b = 1)
    (hu : IsUnit (ι.appTop (a * b))) :
    toP.appTop (f₁.appTop c * f₂.appTop c) = toK.appTop ↑(hu.unit⁻¹) := by
  subst hK h₁ h₂
  have e : ∀ {X Y W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ W) (x : Γ(W, ⊤)),
      (f ≫ g).appTop x = f.appTop (g.appTop x) := fun f g x ↦ by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [e, e] at hs ht
  refine left_inv_eq_right_inv (a := toK.appTop (ι.appTop (a * b))) ?_ ?_
  · simp only [map_mul]
    rw [mul_mul_mul_comm, hs, ht, mul_one]
  · rw [← map_mul, hu.mul_val_inv, map_one]

/-- Pullback of the affine product `xx'` equals pullback of `1/(tt')` from the open carrying the
tame kernel. -/
theorem tameInfinityPuncturedGeometric_pairing :
    (tameInfinityPuncturedGeometricToPlane k).appTop (planePairing k) =
      (tameInfinityPuncturedGeometricToKernelOpen k).appTop
        (tameInfinityKernelArtinSchreierFunction k) :=
  appTop_pairing_of_inverses (tameInfinityPuncturedGeometricToPlane k)
    (tameInfinityPuncturedGeometricToChart k)
    (tameInfinityPuncturedGeometricToKernelOpen k) (tKernel).ι
    (tameInfinityPuncturedGeometricToKernelOpen_comp k) (affinePlane.fst k) (affinePlane.snd k)
    (geometricToSourceLine k) (geometricToTargetLine k) (geometricToPlane_fst' k)
    (geometricToPlane_snd' k) (lineCoordinate k) T ((p).appTop T') (sourceCoordinate_mul_t k)
    (targetCoordinate_mul_tPrime k) (kernelOpen_productUnit k)

end Langlands.Henniart.Laumon
