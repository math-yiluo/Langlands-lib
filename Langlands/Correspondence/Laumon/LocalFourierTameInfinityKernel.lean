import Langlands.Correspondence.Laumon.LocalFourierTameInfinityChart
import Langlands.Correspondence.Laumon.EndKummerRestriction
import Langlands.Correspondence.Laumon.DerivedOpenExtensionPullback
import Langlands.Correspondence.Laumon.EndBaseChange
import Langlands.AlgebraicGeometry.ProEtaleZeroExtensionProjection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Monoidal
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback

/-!
# The local `(∞,∞')` kernel as a pullback of the tame infinity kernel

Along the map `u : T ×_k T' ⟶ 𝔸¹_{T'}` given by the source uniformizer `t`, the open
`tt' ≠ 0` of the tame infinity chart pulls back to the open `η × η'` of the product of end
traits. Pulling back the zero-extended kernel `Kχ(t) ⊗ Lψ(1/(tt'))` of the tame infinity chart
gives the local Fourier kernel of the phase `(∞,∞')` of the Kummer input `Kχ(t)`.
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

open private productCoordinate kernelOpenToBase kernelOpenToGm sourceCoordinateOnOpen
  productCoordinate_isUnit from Langlands.Correspondence.Laumon.LocalTameFourier

section Geometry

variable (k : Type u) [Field k]

/-- The projection `η × η' ⟶ η` to the punctured source trait. -/
abbrev localFourierBothPuncturedSource : localFourierBothPunctured k ⟶ puncturedEnd k .infinity :=
  pullback.snd _ _

/-- The projection `η × η' ⟶ η'` to the punctured target trait. -/
abbrev localFourierBothPuncturedTarget :
    localFourierBothPunctured k ⟶ puncturedEnd k .dualInfinity :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- On `η × η'`, the source projection of the product is the punctured source trait. -/
theorem localFourierBothPunctured_inclusion_source :
    LocalFourierPhase.inclusion k .infinityInfinity ≫ localFourierSource k =
      localFourierBothPuncturedSource k ≫ puncturedEndToTrait k .infinity := by
  simp only [LocalFourierPhase.inclusion, Category.assoc]
  exact pullback.condition

/-- On `η × η'`, the target projection of the product is the punctured target trait. -/
theorem localFourierBothPunctured_inclusion_chart :
    LocalFourierPhase.inclusion k .infinityInfinity ≫ localFourierChart k =
      localFourierBothPuncturedTarget k ≫ puncturedEndToTrait k .dualInfinity := by
  simp only [LocalFourierPhase.inclusion, localFourierBothPuncturedTarget, Category.assoc]
  rw [pullback.condition (f := localFourierChart k) (g := puncturedEndToTrait k .dualInfinity)]

/-- The open `η × η'` of the product consists of the points where both uniformizers are
invertible. -/
theorem range_localFourierBothPunctured_inclusion :
    Set.range (LocalFourierPhase.inclusion k .infinityInfinity) =
      localFourierChart k ⁻¹' Set.range (puncturedEndToTrait k .dualInfinity) ∩
        localFourierSource k ⁻¹' Set.range (puncturedEndToTrait k .infinity) := by
  simp only [LocalFourierPhase.inclusion, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Scheme.Pullback.range_fst, Set.preimage_comp, Set.image_preimage_eq_range_inter]

/-- The range of the punctured end trait is the basic open of the uniformizer. -/
theorem range_puncturedEndToTrait (e : FourierEnd) :
    Set.range (puncturedEndToTrait k e) =
      ((Spec (.of (endRing k))).basicOpen
        ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k e)) : Set _) := by
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.localization_away_comap_range (endField k) (endUniformizer k e)

/-- The preimage of the open `tt' ≠ 0` is the open where both uniformizers are invertible. -/
theorem preimage_tameInfinityKernelOpen :
    (localFourierToTameInfinityChart k ⁻¹ᵁ tameInfinityKernelOpen k :
        Set (localFourierProduct k)) =
      localFourierChart k ⁻¹' Set.range (puncturedEndToTrait k .dualInfinity) ∩
        localFourierSource k ⁻¹' Set.range (puncturedEndToTrait k .infinity) := by
  rw [range_puncturedEndToTrait, range_puncturedEndToTrait, tameInfinityKernelOpen,
    productCoordinate, Scheme.basicOpen_mul, Scheme.Hom.preimage_inf,
    ← Scheme.preimage_basicOpen_top (tameInfinityProjection k), ← Scheme.Hom.comp_preimage,
    localFourierToTameInfinityChart_comp, Scheme.preimage_basicOpen_top,
    localFourierToTameInfinityChart, AffineSpace.homOfVector_appTop_coord,
    ← Scheme.preimage_basicOpen_top]
  rw [Set.inter_comm]
  rfl

/-- The open `η × η'` and the preimage of the open `tt' ≠ 0` have the same points. -/
theorem range_inclusion_eq_range_preimage_ι :
    Set.range (LocalFourierPhase.inclusion k .infinityInfinity) =
      Set.range (localFourierToTameInfinityChart k ⁻¹ᵁ tameInfinityKernelOpen k).ι := by
  rw [Scheme.Opens.range_ι, preimage_tameInfinityKernelOpen,
    range_localFourierBothPunctured_inclusion]

/-- The open `η × η'` is the preimage of the open `tt' ≠ 0`. -/
def localFourierBothPuncturedIso :
    localFourierBothPunctured k ≅
      (localFourierToTameInfinityChart k ⁻¹ᵁ tameInfinityKernelOpen k).toScheme :=
  IsOpenImmersion.isoOfRangeEq (LocalFourierPhase.inclusion k .infinityInfinity) _
    (range_inclusion_eq_range_preimage_ι k)

/-- The restriction `η × η' ⟶ {tt' ≠ 0}` of `u`. -/
def localFourierBothPuncturedToKernelOpen :
    localFourierBothPunctured k ⟶ (tameInfinityKernelOpen k).toScheme :=
  (localFourierBothPuncturedIso k).hom ≫
    (localFourierToTameInfinityChart k ∣_ tameInfinityKernelOpen k)

/-- The open `η × η'` is the pullback of the open `tt' ≠ 0` along `u`. -/
theorem isPullback_localFourierBothPuncturedToKernelOpen :
    IsPullback (localFourierBothPuncturedToKernelOpen k)
      (LocalFourierPhase.inclusion k .infinityInfinity)
      (tameInfinityKernelOpen k).ι (localFourierToTameInfinityChart k) :=
  (isPullback_morphismRestrict (localFourierToTameInfinityChart k)
      (tameInfinityKernelOpen k)).of_iso
    (localFourierBothPuncturedIso k).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [localFourierBothPuncturedToKernelOpen])
    (by simp [localFourierBothPuncturedIso])
    (by simp) (by simp)

/-- The inclusion of the open `η × η'` is quasi-compact. -/
instance quasiCompact_localFourierBothPuncturedInclusion :
    QuasiCompact (LocalFourierPhase.inclusion k .infinityInfinity) := by
  have : IsAffine (localFourierBothPunctured k) := inferInstance
  exact inferInstance

/-- The map `η × η' ⟶ A × A'` with coordinates `(1/t, 1/t')`. It is the map `planeMap` of the
phase `(∞,∞')`, with the affine plane written as a fibre product. -/
def localFourierBothPuncturedPlaneMap :
    localFourierBothPunctured k ⟶
      pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) :=
  LocalFourierPhase.planeMap k .infinityInfinity

theorem localFourierBothPuncturedPlaneMap_fst :
    localFourierBothPuncturedPlaneMap k ≫ pullback.fst _ _ =
      localFourierBothPuncturedSource k ≫ puncturedEndToLine k .infinity :=
  pullback.lift_fst _ _ _

theorem localFourierBothPuncturedPlaneMap_snd :
    localFourierBothPuncturedPlaneMap k ≫ pullback.snd _ _ =
      localFourierBothPuncturedTarget k ≫ puncturedEndToLine k .dualInfinity :=
  pullback.lift_snd _ _ _

/-- The map to the open `tt' ≠ 0` lies over `Spec k`. -/
theorem localFourierBothPuncturedToKernelOpen_over :
    localFourierBothPuncturedToKernelOpen k ≫ (tameInfinityKernelOpen k).ι ≫
        tameInfinityProjection k ≫ endTraitBase k =
      LocalFourierPhase.inclusion k .infinityInfinity ≫ localFourierSource k ≫
        endTraitBase k := by
  rw [← Category.assoc, (isPullback_localFourierBothPuncturedToKernelOpen k).w, Category.assoc,
    ← Category.assoc (localFourierToTameInfinityChart k), localFourierToTameInfinityChart_comp]
  congr 1
  exact pullback.condition.symm

/-- The coordinate map of `η × η'` lies over `Spec k`. -/
theorem localFourierBothPuncturedPlaneMap_over :
    localFourierBothPuncturedPlaneMap k ≫ pullback.fst _ _ ≫ (affineLine k ↘ Spec (.of k)) =
      LocalFourierPhase.inclusion k .infinityInfinity ≫ localFourierSource k ≫
        endTraitBase k := by
  rw [← Category.assoc, localFourierBothPuncturedPlaneMap_fst, Category.assoc,
    puncturedEndToLine_over, ← Category.assoc, ← localFourierBothPunctured_inclusion_source,
    Category.assoc]

end Geometry

section Sections

variable (k : Type u) [Field k]

private theorem appTop_appTop_of_comp_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (hfg : f ≫ g = h) (s : Γ(Z, ⊤)) : f.appTop (g.appTop s) = h.appTop s := by
  subst hfg
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

private theorem specMap_appTop_ΓSpecIso_inv' {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  have h := congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.comp_apply] at h
  exact h.symm

/-- The generic point of an end trait pulls a function back to its image in the end field. -/
theorem puncturedEndToTrait_appTop_ΓSpecIso_inv (e : FourierEnd) (x : endRing k) :
    (puncturedEndToTrait k e).appTop ((Scheme.ΓSpecIso (.of (endRing k))).inv x) =
      (Scheme.ΓSpecIso (.of (endField k))).inv (x : endField k) :=
  specMap_appTop_ΓSpecIso_inv' (CommRingCat.ofHom (endRing k).subtype) x

private theorem endLineCoordinate_mul_endUniformizer (e : FourierEnd)
    (he : e.coordinateExponent = -1) :
    endLineCoordinate k e * ((endUniformizer k e : endRing k) : endField k) = 1 := by
  rw [endLineCoordinate, he, zpow_neg_one, inv_mul_cancel₀ (endUniformizer_coe_ne_zero k e)]

/-- The map `u` pulls the coordinate of the tame infinity chart back to the source
uniformizer. -/
theorem localFourierToTameInfinityChart_appTop_coord :
    (localFourierToTameInfinityChart k).appTop
        (AffineSpace.coord (endTrait k .dualInfinity) PUnit.unit) =
      (localFourierSource k).appTop (sourceInfinityUniformizerSection k) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- The source uniformizer `t` restricted to `η × η'`. -/
theorem inclusion_appTop_sourceUniformizer :
    (LocalFourierPhase.inclusion k .infinityInfinity).appTop
        ((localFourierSource k).appTop (sourceInfinityUniformizerSection k)) =
      (localFourierBothPuncturedSource k).appTop ((Scheme.ΓSpecIso (.of (endField k))).inv
        ((endUniformizer k .infinity : endRing k) : endField k)) := by
  rw [appTop_appTop_of_comp_eq (localFourierBothPunctured_inclusion_source k),
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sourceInfinityUniformizerSection,
    puncturedEndToTrait_appTop_ΓSpecIso_inv]

/-- The target uniformizer `t'` restricted to `η × η'`. -/
theorem inclusion_appTop_targetUniformizer :
    (LocalFourierPhase.inclusion k .infinityInfinity).appTop
        ((localFourierChart k).appTop
          ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity))) =
      (localFourierBothPuncturedTarget k).appTop ((Scheme.ΓSpecIso (.of (endField k))).inv
        ((endUniformizer k .dualInfinity : endRing k) : endField k)) := by
  rw [appTop_appTop_of_comp_eq (localFourierBothPunctured_inclusion_chart k),
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, puncturedEndToTrait_appTop_ΓSpecIso_inv]

/-- The pairing `xx'` pulls back to `1/(tt')` on `η × η'`: a section `b` of the open
`tt' ≠ 0` inverse to `tt'` restricts to the pullback of the pairing. -/
theorem localFourierBothPuncturedToKernelOpen_appTop_eq (b : Γ(tameInfinityKernelOpen k, ⊤))
    (hb : b * (tameInfinityKernelOpen k).ι.appTop
      (AffineSpace.coord (endTrait k .dualInfinity) PUnit.unit *
        (tameInfinityProjection k).appTop
          ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity))) = 1) :
    (localFourierBothPuncturedToKernelOpen k).appTop b =
      (localFourierBothPuncturedPlaneMap k).appTop
        (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) := by
  let incl := LocalFourierPhase.inclusion k .infinityInfinity
  let q := localFourierBothPuncturedSource k
  let q' := localFourierBothPuncturedTarget k
  let Γη := Scheme.ΓSpecIso (.of (endField k))
  let t : endField k := ((endUniformizer k .infinity : endRing k) : endField k)
  let t' : endField k := ((endUniformizer k .dualInfinity : endRing k) : endField k)
  let s := AffineSpace.coord (endTrait k .dualInfinity) PUnit.unit *
    (tameInfinityProjection k).appTop
      ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity))
  let x := q.appTop (Γη.inv t) * q'.appTop (Γη.inv t')
  have hx : (localFourierBothPuncturedToKernelOpen k).appTop
      ((tameInfinityKernelOpen k).ι.appTop s) = x := by
    calc (localFourierBothPuncturedToKernelOpen k).appTop ((tameInfinityKernelOpen k).ι.appTop s)
        = (incl ≫ localFourierToTameInfinityChart k).appTop s :=
          appTop_appTop_of_comp_eq (isPullback_localFourierBothPuncturedToKernelOpen k).w s
      _ = incl.appTop ((localFourierToTameInfinityChart k).appTop
            (AffineSpace.coord (endTrait k .dualInfinity) PUnit.unit) *
          (localFourierToTameInfinityChart k).appTop ((tameInfinityProjection k).appTop
            ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity)))) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul]
      _ = incl.appTop ((localFourierSource k).appTop (sourceInfinityUniformizerSection k) *
          (localFourierChart k).appTop
            ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity))) := by
          rw [localFourierToTameInfinityChart_appTop_coord,
            appTop_appTop_of_comp_eq (localFourierToTameInfinityChart_comp k)]
      _ = x := by
          rw [map_mul, inclusion_appTop_sourceUniformizer, inclusion_appTop_targetUniformizer]
  have hp : (localFourierBothPuncturedPlaneMap k).appTop
        (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) =
      q.appTop (Γη.inv (endLineCoordinate k .infinity)) *
        q'.appTop (Γη.inv (endLineCoordinate k .dualInfinity)) := by
    rw [AffineSpace.stdPairing, Finset.univ_unique, Finset.sum_singleton, map_mul,
      appTop_appTop_of_comp_eq (localFourierBothPuncturedPlaneMap_fst k),
      appTop_appTop_of_comp_eq (localFourierBothPuncturedPlaneMap_snd k),
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, puncturedEndToLine_appTop_coord, puncturedEndToLine_appTop_coord]
  have h₁ : q.appTop (Γη.inv (endLineCoordinate k .infinity)) * q.appTop (Γη.inv t) = 1 := by
    rw [← map_mul, ← map_mul, endLineCoordinate_mul_endUniformizer k .infinity rfl, map_one,
      map_one]
  have h₂ : q'.appTop (Γη.inv (endLineCoordinate k .dualInfinity)) * q'.appTop (Γη.inv t') =
      1 := by
    rw [← map_mul, ← map_mul, endLineCoordinate_mul_endUniformizer k .dualInfinity rfl, map_one,
      map_one]
  have hP : (localFourierBothPuncturedPlaneMap k).appTop
      (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) * x = 1 := by
    rw [hp, mul_mul_mul_comm, h₁, h₂, one_mul]
  have hB : (localFourierBothPuncturedToKernelOpen k).appTop b * x = 1 := by
    rw [← hx, ← map_mul, hb, map_one]
  calc (localFourierBothPuncturedToKernelOpen k).appTop b
      = (localFourierBothPuncturedToKernelOpen k).appTop b *
          ((localFourierBothPuncturedPlaneMap k).appTop
            (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) * x) := by
        rw [hP, mul_one]
    _ = (localFourierBothPuncturedToKernelOpen k).appTop b * x *
          (localFourierBothPuncturedPlaneMap k).appTop
            (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))) := by ring
    _ = _ := by rw [hB, one_mul]

/-- On `η × η'`, the coordinate `t` of `𝔾_m` restricted from the open `tt' ≠ 0` is the
source uniformizer. -/
private theorem localFourierBothPuncturedToKernelOpen_comp_kernelOpenToGm :
    localFourierBothPuncturedToKernelOpen k ≫ kernelOpenToGm k =
      localFourierBothPuncturedSource k ≫ endUniformizerToGm k .infinity := by
  have h₁ : kernelOpenToGm k ≫ gmStructure k = kernelOpenToBase k :=
    gmUnitHom_comp_gmStructure (k := k) _ _ _
  have h₂ : (kernelOpenToGm k).appTop (gmCoordinate k) = sourceCoordinateOnOpen k :=
    gmUnitHom_appTop_gmCoordinate (k := k) _ _ _
  apply gm_hom_ext
  · rw [Category.assoc, h₁, Category.assoc, endUniformizerToGm, gmSpecHom_comp_gmStructure]
    calc localFourierBothPuncturedToKernelOpen k ≫ kernelOpenToBase k
        = LocalFourierPhase.inclusion k .infinityInfinity ≫ localFourierSource k ≫
            endTraitBase k := localFourierBothPuncturedToKernelOpen_over k
      _ = localFourierBothPuncturedSource k ≫ puncturedEndToTrait k .infinity ≫
            endTraitBase k := by
          rw [← Category.assoc, localFourierBothPunctured_inclusion_source, Category.assoc]
      _ = _ := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp]
          rfl
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h₂, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, endUniformizerToGm, gmSpecHom_appTop_gmCoordinate]
    calc (localFourierBothPuncturedToKernelOpen k).appTop (sourceCoordinateOnOpen k)
        = (LocalFourierPhase.inclusion k .infinityInfinity ≫
            localFourierToTameInfinityChart k).appTop
              (AffineSpace.coord (endTrait k .dualInfinity) PUnit.unit) :=
          appTop_appTop_of_comp_eq (isPullback_localFourierBothPuncturedToKernelOpen k).w _
      _ = (LocalFourierPhase.inclusion k .infinityInfinity).appTop
            ((localFourierSource k).appTop (sourceInfinityUniformizerSection k)) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            localFourierToTameInfinityChart_appTop_coord]
      _ = _ := inclusion_appTop_sourceUniformizer k

end Sections

section Kernel

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
  (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The Artin–Schreier factor `Lψ(1/(tt'))` of the tame infinity kernel restricts on `η × η'`
to the pullback of the Fourier kernel `Lψ(xx')` along the coordinates `(1/t, 1/t')`. -/
theorem nonempty_iso_localFourierBothPunctured_artinSchreier
    (b : Γ(tameInfinityKernelOpen k, ⊤))
    (hb : b * (tameInfinityKernelOpen k).ι.appTop
      (AffineSpace.coord (endTrait k .dualInfinity) PUnit.unit *
        (tameInfinityProjection k).appTop
          ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity))) = 1) :
    letI : (tameInfinityKernelOpen k).toScheme.Over (Spec (.of k)) :=
      ⟨(tameInfinityKernelOpen k).ι ≫ tameInfinityProjection k ≫ endTraitBase k⟩
    Nonempty (L((localFourierBothPuncturedToKernelOpen k)^*⟦Λ⟧).obj
        ((DerivedCategory.singleFunctor _ 0).obj (condensedArtinSchreierSheafOf Λ k
          (tameInfinityKernelOpen k).toScheme (condensedFourierCharacter k ℓ ψ) b)) ≅
      L((LocalFourierPhase.planeMap k .infinityInfinity)^*⟦Λ⟧).obj
        (arithmeticFourierKernel k ℓ ψ).obj) := by
  let : (tameInfinityKernelOpen k).toScheme.Over (Spec (.of k)) :=
    ⟨(tameInfinityKernelOpen k).ι ≫ tameInfinityProjection k ≫ endTraitBase k⟩
  let : (localFourierBothPunctured k).Over (Spec (.of k)) :=
    ⟨LocalFourierPhase.inclusion k .infinityInfinity ≫ localFourierSource k ≫ endTraitBase k⟩
  let : (pullback (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k))).Over
      (Spec (.of k)) := ⟨pullback.fst _ _ ≫ affineLine k ↘ Spec (.of k)⟩
  have : (localFourierBothPuncturedToKernelOpen k).IsOver (Spec (.of k)) :=
    ⟨localFourierBothPuncturedToKernelOpen_over k⟩
  have : (localFourierBothPuncturedPlaneMap k).IsOver (Spec (.of k)) :=
    ⟨localFourierBothPuncturedPlaneMap_over k⟩
  obtain ⟨e₁⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback Λ k
    (localFourierBothPuncturedToKernelOpen k) (condensedFourierCharacter k ℓ ψ) b
  obtain ⟨e₂⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback Λ k
    (localFourierBothPuncturedPlaneMap k) (condensedFourierCharacter k ℓ ψ)
    (AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)))
  rw [localFourierBothPuncturedToKernelOpen_appTop_eq k b hb] at e₁
  exact ⟨e₁ ≪≫ e₂.symm⟩

/-- **Kernel identification.** Pulling back the zero-extended tame infinity kernel
`j_!(Kχ(t) ⊗ Lψ(1/(tt')))` along `u : T ×_k T' ⟶ 𝔸¹_{T'}` gives the local Fourier kernel of
the phase `(∞,∞')` of the Kummer input `Kχ(t)` on the punctured source trait. -/
theorem nonempty_iso_localFourierToTameInfinityChart_tameInfinityKernel :
    Nonempty (L((localFourierToTameInfinityChart k)^*⟦Λ⟧).obj
        (tameInfinityKernel k ℓ n hζ₀ χ ψ) ≅
      (localFourierKernel ℓ ψ .infinityInfinity).obj
        (localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ))) := by
  let : (tameInfinityKernelOpen k).toScheme.Over (Spec (.of k)) := ⟨kernelOpenToBase k⟩
  let incl := LocalFourierPhase.inclusion k .infinityInfinity
  let uW := localFourierBothPuncturedToKernelOpen k
  let q := localFourierBothPuncturedSource k
  let b : Γ(tameInfinityKernelOpen k, ⊤) := ↑((productCoordinate_isUnit k).unit⁻¹)
  have hb : b * (tameInfinityKernelOpen k).ι.appTop
      (AffineSpace.coord (endTrait k .dualInfinity) PUnit.unit *
        (tameInfinityProjection k).appTop
          ((Scheme.ΓSpecIso (.of (endRing k))).inv (endUniformizer k .dualInfinity))) = 1 := by
    have h := Units.inv_mul (productCoordinate_isUnit k).unit
    rw [IsUnit.unit_spec] at h
    exact h
  let K₀ := (DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)
  let A := L((kernelOpenToGm k)^*⟦Λ⟧).obj K₀
  let B := (DerivedCategory.singleFunctor _ 0).obj (condensedArtinSchreierSheafOf Λ k
    (tameInfinityKernelOpen k).toScheme (condensedFourierCharacter k ℓ ψ) b)
  let C := localFourierInput ℓ (endKummerSheaf k ℓ n hζ₀ .infinity χ)
  obtain ⟨eB⟩ := nonempty_iso_localFourierBothPunctured_artinSchreier k ℓ ψ b hb
  have hK : q ≫ endUniformizerToGm k .infinity = uW ≫ kernelOpenToGm k :=
    (localFourierBothPuncturedToKernelOpen_comp_kernelOpenToGm k).symm
  have hS : q ≫ puncturedEndToTrait k .zero = incl ≫ localFourierSource k :=
    (localFourierBothPunctured_inclusion_source k).symm
  let eA : L((uW)^*⟦Λ⟧).obj A ≅
      L((incl ≫ localFourierSource k)^*⟦Λ⟧).obj
        (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj C) :=
    ((leftDerivedUpperStarComp Λ uW (kernelOpenToGm k)).app K₀).symm ≪≫
      (leftDerivedUpperStarCompOfEq Λ hK).app K₀ ≪≫
      L((q)^*⟦Λ⟧).mapIso (endUniformizerKummerPullbackIso k ℓ n hζ₀ .infinity χ) ≪≫
      (Langlands.ProEtale.leftDerivedUpperStarLowerShriekIsoOfEq Λ hS C).symm
  exact ⟨Langlands.Henniart.Laumon.derivedOpenExtensionPullbackIso Λ
      (isPullback_localFourierBothPuncturedToKernelOpen k) ((tensorRight B).obj A) ≪≫
    D((incl)_!open⟦Λ⟧).mapIso ((Functor.Monoidal.μIso L((uW)^*⟦Λ⟧) A B).symm ≪≫ (eA ⊗ᵢ eB))⟩

end Kernel

end Langlands.Henniart.Laumon
