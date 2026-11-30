import Langlands.Global.AdelicRelativeEisensteinBasis
import Langlands.Global.AdelicEisensteinLineContinuation
import Langlands.Global.AdelicEisensteinStandardizationReduction
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.AdelicWeylParameterEquivalence

/-! # Imaginary parameter shifts of the full-source relative series -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Langlands.Analysis.Meromorphic
  Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G}
  {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)

local notation "Param[" L "]" => ComplexCharacterParameter F (fam.P L)
local notation "RealParam[" L "]" => RealCharacterParameter F (fam.P L)
local notation "Fun" => AdelicGroupPoints F G → ℂ

omit [NumberField F] in
private theorem parameterRestrict_imaginary {P Q : GroupScheme (Spec (CommRingCat.of F))}
    (f : P ⟶ Q) (y : RealCharacterParameter F Q) :
    parameterRestrict f (imaginaryParameter F Q y) =
      imaginaryParameter F P (realCharacterParameterPullback f y) := by
  induction y using TensorProduct.inductionOn with
  | tmul s χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem realCharacterParameterPullback_nested_injective {L J : StandardIndex F G fam.i fam.ν}
    (hLJ : L ≤ J) :
    Function.Injective (realCharacterParameterPullback (F := F) (fam.nestedParabolicHom hLJ)) := by
  intro x y hxy
  have hparam := congrArg (imaginaryParameter F (fam.P L)) hxy
  rw [← parameterRestrict_imaginary, ← parameterRestrict_imaginary] at hparam
  let rJ : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩
  apply imaginaryParameter_injective (fam.P J)
  apply (eisensteinPositiveParameters F G (fam.P J) (fam.M J) _ (fam.p J) (fam.l J)
    (fam.a J) rJ).2
  funext a
  obtain ⟨lift, hlift⟩ := fam.exists_positiveSplitComponent_lift hLJ a
  have h := congrArg (fun p => parameterPower F (fam.P L) p lift.val) hparam
  simpa only [parameterPower_parameterRestrict, hlift] using h

namespace StandardBruhatConstantTermData

private theorem inclusion_eq_nested (w : b.Index) :
    (b.piece w).target.inclusion = fam.nestedParabolicHom (b.targetIndex_le w) := by
  let : Mono (fam.p J) := (Grp.forget _).mono_of_mono_map (f := fam.p J)
    (fam.isCompatible J).parabolic.isClosedSubgroup.mono_overHom
  apply (cancel_mono (fam.p J)).mp
  rw [(b.piece w).target.inclusion_comp, fam.nestedParabolicHom_comp]

private theorem source_inclusion_isIso (w : b.FullSourceIndex) :
    IsIso (b.piece w.val).source.inclusion := by
  have hi (L : StandardIndex F G fam.i fam.ν) (u : fam.P L ⟶ fam.P I)
      (hL : L = I) (hu : u ≫ fam.p I = fam.p L) : IsIso u := by
    subst L
    let : Mono (fam.p I) := (Grp.forget _).mono_of_mono_map (f := fam.p I)
      (fam.isCompatible I).parabolic.isClosedSubgroup.mono_overHom
    have h : u = 𝟙 (fam.P I) := (cancel_mono (fam.p I)).mp (by simpa only [Category.id_comp] using hu)
    rw [h]
    infer_instance
  exact hi _ _ w.property (b.piece w.val).source.inclusion_comp

/-- The transported inducing parameter on a full-source cell, over the reals. -/
def transportedRealParameter (w : b.Index) : RealParam[I] →ₗ[ℝ] RealParam[b.targetIndex w] :=
  (realWeylParameter (fam.l (b.sourceIndex w)) (b.piece w).conjugation
    (b.targetLeviRetraction w)).comp (realCharacterParameterPullback (b.piece w).source.inclusion)

theorem transportedParameter_imaginary (w : b.Index) (x : RealParam[I]) :
    b.transportedParameter w (imaginaryParameter F (fam.P I) x) =
      imaginaryParameter F (fam.P (b.targetIndex w)) (b.transportedRealParameter w x) := by
  change weylParameter (fam.l (b.sourceIndex w)) (b.piece w).conjugation (b.targetLeviRetraction w)
    (parameterRestrict (b.piece w).source.inclusion (imaginaryParameter F (fam.P I) x)) = _
  rw [parameterRestrict_imaginary, weylParameter_imaginaryParameter]
  rfl

/-- The complex parameter transport of a full-source Bruhat cell is bijective. -/
theorem transportedParameter_bijective (w : b.FullSourceIndex) :
    Function.Bijective (b.transportedParameter w.val) := by
  let s := (b.piece w.val).source.inclusion
  let : IsIso s := b.source_inclusion_isIso w
  let : IsIso (b.piece w.val).conjugation := (b.piece w.val).weylLevi.isIso
  obtain ⟨eW, heW⟩ := exists_weylParameter_linearEquiv (fam.l (b.sourceIndex w.val))
    (fam.l (b.targetIndex w.val)) (fam.isCompatible _).levi (fam.isCompatible _).levi
    (b.piece w.val).conjugation (b.targetLeviRetraction w.val) (b.targetLeviRetraction_comp w.val)
  have he : ((parameterRestrictEquiv (asIso s)).trans eW).toLinearMap = b.transportedParameter w.val := by
    apply LinearMap.ext
    intro x
    change ((parameterRestrictEquiv (asIso s)).trans eW) x = _
    rw [LinearEquiv.trans_apply, parameterRestrictEquiv_apply]
    change eW.toLinearMap _ = _
    rw [heW]
    rfl
  rw [← he]
  exact ((parameterRestrictEquiv (asIso s)).trans eW).bijective

theorem transportedRealParameter_bijective (w : b.FullSourceIndex) :
    Function.Bijective (b.transportedRealParameter w.val) := by
  have hC := b.transportedParameter_bijective w
  refine ⟨fun x y heq => imaginaryParameter_injective (fam.P I) (hC.injective ?_), ?_⟩
  · rw [b.transportedParameter_imaginary, b.transportedParameter_imaginary, heq]
  · intro y
    obtain ⟨lam, hlam⟩ := hC.surjective (realToComplexParameter (fam.P (b.targetIndex w.val)) y)
    refine ⟨parameterRealPart F (fam.P I) lam, ?_⟩
    have hreal := congrArg (parameterRealPart F (fam.P (b.targetIndex w.val))) hlam
    change parameterRealPart F (fam.P (b.targetIndex w.val))
      (parameterRestrict (b.targetLeviRetraction w.val ≫ (b.piece w.val).conjugation ≫ fam.l (b.sourceIndex w.val))
        (parameterRestrict (b.piece w.val).source.inclusion lam)) = _ at hreal
    rw [parameterRealPart_pullback, parameterRealPart_pullback] at hreal
    refine hreal.trans ?_
    clear hreal hlam
    induction y using TensorProduct.inductionOn with
    | tmul s χ => simp [realToComplexParameter_tmul, parameterRealPart_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (hKJ : IsIwasawaCompact (fam.p J) K)
  (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)

set_option maxHeartbeats 2100000 in
/-- The continuation of a full-source relative series has the imaginary shift law of the
outer parabolic in the original inducing coordinates. -/
def FullSourceRelativeShiftStatement : Prop :=
  ∀ (w : b.FullSourceIndex) (ψ : Fun) (S : Param[I] → Fun) (D : Set Param[I]),
    Set.range (imaginaryParameter F (fam.P I)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => S lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      S lam = relativeEisensteinSeries (b.piece w.val).target.inclusion (fam.p J)
        (b.targetIwasawa hKmin w.val) ψ (b.transportedParameter w.val lam)) →
    ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealParam[I]),
      ∃ (V : Submodule ℝ (Fin n → ℝ)) (L : V →ₗ[ℝ] RealParam[J]),
        Function.Surjective L ∧
        (∀ (v : V) (x : Fin n → ℝ) g,
          S (imaginaryParameter F (fam.P I) (e (x + v.val))) g =
            hKJ.heightPower (imaginaryParameter F (fam.P J) (L v)) g *
              S (imaginaryParameter F (fam.P I) (e x)) g) ∧
        ∀ g, Continuous (fun x => S (imaginaryParameter F (fam.P I) (e x)) g)

set_option maxHeartbeats 3200000 in
theorem fullSourceRelativeShift :
    b.FullSourceRelativeShiftStatement hKmin hKJ r hA hT := by
  intro w ψ S D hD hS hregular n e
  obtain ⟨R, hR⟩ := hregular
  let s := (b.piece w.val).target.inclusion
  let eW := LinearEquiv.ofBijective (b.transportedRealParameter w.val) (b.transportedRealParameter_bijective w)
  let lift := e.symm.toLinearMap.comp (eW.symm.toLinearMap.comp (realCharacterParameterPullback s))
  have hinj : Function.Injective lift :=
    e.symm.injective.comp (eW.symm.injective.comp (by
      change Function.Injective (realCharacterParameterPullback (F := F) (b.piece w.val).target.inclusion)
      rw [b.inclusion_eq_nested]
      exact realCharacterParameterPullback_nested_injective (b.targetIndex_le w.val)))
  let E := LinearEquiv.ofInjective lift hinj
  let L := E.symm.toLinearMap
  refine ⟨LinearMap.range lift, L, E.symm.surjective, ?_, fun g =>
    (contDiff_comp_imaginaryParameter e (hS g) hD).continuous⟩
  intro v x g
  have hV : eW (e v.val) = realCharacterParameterPullback s (L v) := by
    have hh := LinearEquiv.ofInjective_symm_apply lift (h := hinj) v
    change e.symm (eW.symm (realCharacterParameterPullback s (L v))) = v.val at hh
    rw [← hh, e.apply_symm_apply, eW.apply_symm_apply]
  let shift := imaginaryParameter F (fam.P I) (e v.val)
  let outer := imaginaryParameter F (fam.P J) (L v)
  let lam := imaginaryParameter F (fam.P I) (e x)
  have hshift : b.transportedParameter w.val shift = parameterRestrict s outer := by
    rw [b.transportedParameter_imaginary, parameterRestrict_imaginary]
    exact congrArg (imaginaryParameter F _) hV
  have hshiftD : lam + shift ∈ D := hD ⟨e x + e v.val, by simp only [map_add]; rfl⟩
  have hlamD : lam ∈ D := hD ⟨e x, rfl⟩
  rw [map_add, map_add]
  change S (lam + shift) g = hKJ.heightPower outer g * S lam g
  have hL := (hS g).comp_add_const shift
  have hRmul : IsMeromorphicInCoordinatesOn (fun t => hKJ.heightPower outer g * S t g) D := by
    let : FiniteDimensional ℂ Param[I] := (hS g).1
    simpa only [Set.univ_inter, Pi.mul_def] using
      (isMeromorphicInCoordinatesOn_const (hKJ.heightPower outer g)).mul (hS g)
  apply r.eqOn_of_regularParameter hA hT fam.connectedReductive hL hRmul R _ ⟨hshiftD, hlamD⟩
  intro mu hmu
  have hmuShift : r.IsRegularParameter hA hT R (mu + shift) :=
    (EisensteinLine.isRegularParameter_add_imaginaryParameter r hA hT mu (e v.val)).mpr hmu
  change S (mu + shift) g = _
  rw [hR _ hmuShift, hR _ hmu, map_add, hshift]
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let : IsClosedImmersion (s ≫ fam.p J).hom.hom.left := by
    rw [(b.piece w.val).target.inclusion_comp]
    exact fam.isClosedImmersion_p (b.targetIndex w.val)
  exact relativeEisensteinSeries_add_parameterRestrict s (fam.p J) hKJ (b.targetIwasawa hKmin w.val)
    ψ _ outer g

end StandardBruhatConstantTermData
end Langlands.Global.StandardParabolicFamily
