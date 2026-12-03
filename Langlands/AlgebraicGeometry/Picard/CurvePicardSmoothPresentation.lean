import Langlands.AlgebraicGeometry.ArtinianLiftingSmooth
import Langlands.AlgebraicGeometry.Modules.NoetherianSeparatedQuasicoherentVanishingProof
import Langlands.AlgebraicGeometry.Modules.RationalFibreVanishing
import Langlands.AlgebraicGeometry.Picard.AffineBaseChangeKernel
import Langlands.AlgebraicGeometry.Picard.ArtinianColengthOnePullback
import Langlands.AlgebraicGeometry.Picard.RelativeSpaceCartesian
import Langlands.AlgebraicGeometry.Picard.SquareZeroPicardObstruction
import Langlands.AlgebraicGeometry.Picard.StackAtlas
import Langlands.AlgebraicGeometry.SmoothThickeningLiftingProof

/-! # Smooth parameter schemes for the Picard stack of a family of curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.AlgebraicGeometry.Picard

open PicardGroupoid

variable {X S : Scheme.{u}} (f : X ⟶ S)

private abbrev quotientTestMap {B' B : Type u} [CommRing B'] [CommRing B]
    (φ : B' →+* B) (β : Spec (.of B') ⟶ S) :
    Over.mk (Spec.map (CommRingCat.ofHom φ) ≫ β) ⟶ Over.mk β :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ)) rfl

private lemma relativeMap_ker_pow_eq_bot {B' B : Type u} [CommRing B'] [CommRing B]
    (φ : B' →+* B) (β : Spec (.of B') ⟶ S) (surj : Function.Surjective φ)
    {n : ℕ} (h : RingHom.ker φ ^ n = ⊥) :
    ((relativeSpace f).map (quotientTestMap φ β)).ker ^ n = ⊥ := by
  let sq := relativeProjection_isPullback f (quotientTestMap φ β)
  rw [← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  exact AffineBaseChangeKernel.ker_pow_eq_bot φ (pullback.fst β f) surj n h

private lemma lineBundle_lift_of_fibre_dim_le_one [IsProper f]
    (hDim : ∀ (k : Type u) [Field k] (t : Spec (.of k) ⟶ S),
      topologicalKrullDim (pullback t f : Scheme.{u}) ≤ 1)
    {B' B : Type u} [CommRing B'] [CommRing B] [IsLocalRing B'] [IsArtinianRing B']
    (φ : B' →+* B) (surj : Function.Surjective φ) (hφ : RingHom.ker φ ^ 2 = ⊥)
    (β : Spec (.of B') ⟶ S)
    (L : LineBundle ((relativeSpace f).obj (Over.mk (Spec.map (CommRingCat.ofHom φ) ≫ β)))) :
    ∃ M : LineBundle ((relativeSpace f).obj (Over.mk β)),
      Nonempty (((LineBundle.pullback ((relativeSpace f).map (quotientTestMap φ β))).obj
        M).obj ≅ L.obj) := by
  let p := pullback.fst β f
  let j := (relativeSpace f).map (quotientTestMap φ β)
  have : IsClosedImmersion j :=
    relativeSpace_map_property f @IsClosedImmersion _ (IsClosedImmersion.spec_of_surjective _ surj)
  have : CompactSpace ((relativeSpace f).obj (Over.mk β)) :=
    QuasiCompact.compactSpace_of_compactSpace p
  have : IsLocallyNoetherian (pullback β f : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian (pullback β f : Scheme.{u}) := ⟨⟩
  have : CompactSpace ((relativeSpace f).obj (Over.mk (Spec.map (CommRingCat.ofHom φ) ≫ β))) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.fst (Spec.map (CommRingCat.ofHom φ) ≫ β) f)
  have : (pullback β f : Scheme.{u}).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from p]
    have : IsSeparated p := inferInstanceAs (IsSeparated (pullback.fst β f))
    infer_instance
  let ρ := IsLocalRing.residue B'
  let jκ := (relativeSpace f).map (quotientTestMap ρ β)
  have : IsClosedImmersion jκ := relativeSpace_map_property f @IsClosedImmersion _
    (IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective)
  obtain ⟨n, hn⟩ := ArtinianColengthOne.isNilpotent_maximalIdeal (Λ := B')
  have hNil : IsNilpotent jκ.ker := by
    refine ⟨n, relativeMap_ker_pow_eq_bot f ρ β IsLocalRing.residue_surjective ?_⟩
    change RingHom.ker (IsLocalRing.residue B') ^ n = ⊥
    rw [IsLocalRing.ker_residue]
    exact hn
  have hHomeo : IsHomeomorph jκ :=
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨jκ.isClosedEmbedding.isEmbedding, UnitSheafPushforward.nilpotentClosedImmersion_surjective jκ
        hNil⟩
  have hdim : topologicalKrullDim (pullback β f : Scheme.{u}) ≤ (1 : WithBot ℕ∞) :=
    (IsHomeomorph.topologicalKrullDim_eq jκ hHomeo).symm.trans_le
      (hDim _ (Spec.map (CommRingCat.ofHom ρ) ≫ β))
  let I := StructureKernelModule.kernelModule j
  have h2 := Modules.noetherianSeparatedQuasicoherentVanishing _ _ p 1
    (by simpa only [Nat.cast_one] using hdim) I
    (StructureKernelModule.kernelModule_isQuasicoherent j) 2 (by decide)
  have h2' := (Modules.DerivedSections.isZero_cohomology_iff_relativeCohomology p 2 I).mpr h2
  let : Subsingleton (SquareZeroUnitCohomology.idealCohomology j 2) :=
    ModuleCat.isZero_iff_subsingleton.mp h2'
  exact (SquareZeroPicardObstruction.lineBundle_lift_iff j
    (relativeMap_ker_pow_eq_bot f φ β surj hφ) L).mpr (Subsingleton.elim _ _)

/-- Every locally finite type smooth scheme presentation of the Picard stack of
a proper family with fibres of dimension at most one is smooth over the locally
noetherian base. Line bundles lift over elementary Artinian thickenings because
the obstruction lies in the second cohomology of a quasi-coherent ideal. -/
theorem smooth_of_curvePicardPresentation [IsProper f] [IsLocallyNoetherian S]
    (hDim : ∀ (k : Type u) [Field k] (t : Spec (.of k) ⟶ S),
      topologicalKrullDim (pullback t f : Scheme.{u}) ≤ 1)
    {U : Over S} (L : LineBundle ((relativeSpace f).obj U))
    (hL : IsSmoothSurjectivePresentation f L) [LocallyOfFiniteType U.hom] : Smooth U.hom := by
  apply ArtinianLiftingSmooth.smooth_of_liftsArtinian
  intro B' B _ _ _ _ _ _ φ hφ hel α β hαβ _
  let q := CommRingCat.ofHom φ
  let T := Over.mk β
  let T₀ := Over.mk (Spec.map q ≫ β)
  let a : T₀ ⟶ U := Over.homMk α hαβ
  let L₀ := (LineBundle.pullback ((relativeSpace f).map a)).obj L
  have hsq : RingHom.ker φ ^ 2 = ⊥ := by
    rw [pow_two]
    exact le_antisymm
      ((mul_le_mul' (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)) le_rfl).trans_eq hel)
      bot_le
  obtain ⟨M, ⟨eM⟩⟩ := lineBundle_lift_of_fibre_dim_le_one f hDim φ hφ hsq β L₀
  obtain ⟨P, ⟨e⟩, hP, _⟩ := hL T M
  let Z₀ : Over T.left := Over.mk (Spec.map q)
  let Z : Over T.left := Over.mk (𝟙 T.left)
  let z₀ : PointFiberPoints f L M Z₀ := ⟨a, Core.isoMk (ObjectProperty.isoMk _ eM.symm)⟩
  let a₀ : Z₀ ⟶ P := (e.inv.app (op Z₀) ⟨z₀⟩).down
  let := hP
  obtain ⟨γ, hγ₀, hγ⟩ := Langlands.AlgebraicGeometry.smoothThickeningLifting P.hom q hφ
    ⟨2, hsq⟩ a₀.left (𝟙 T.left) ((Over.w a₀).trans (Category.comp_id _).symm)
  let b : Z ⟶ P := Over.homMk γ hγ
  let r : Z₀ ⟶ Z := Over.homMk (Spec.map q) (Category.comp_id _)
  have hb : r ≫ b = a₀ := Over.OverMorphism.ext hγ₀
  let y := (e.hom.app (op Z) ⟨b⟩).down.1
  refine ⟨y.left, ?_, ?_⟩
  · have hy := Over.w y
    change y.left ≫ U.hom = 𝟙 T.left ≫ β at hy
    exact hy.trans (Category.id_comp β)
  · have hn := NatTrans.naturality_apply e.hom r.op (⟨b⟩ :
      ((AlgebraicSpace.schemeYoneda T.left).obj P).obj (op Z))
    change e.hom.app (op Z₀) ⟨r ≫ b⟩ = _ at hn
    rw [hb] at hn
    have h₀ : e.hom.app (op Z₀) ⟨a₀⟩ = ⟨z₀⟩ := Iso.inv_hom_id_app_apply e _ _
    rw [h₀] at hn
    exact (congrArg (fun w : (pointFiberPresheaf f L M).obj (op Z₀) ↦ w.down.1.left) hn).symm

end Langlands.AlgebraicGeometry.Picard
