import Langlands.Endoscopy.TransferFactor.ArchIndependenceReduction
import Langlands.Endoscopy.TransferFactor.ChoicePointNormalization

/-! # The five-term product at the point of the choice -/

noncomputable section

section

set_option linter.unusedSectionVars false

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

section

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

set_option maxHeartbeats 1000000 in
/-- Over the separable closure `K` of a field `F` of characteristic zero, every point of `G(K)` is
the product of the image of a point of the simply connected cover `G_sc(K)` of the derived group
and a point of the maximal torus `T(K)` of `a`. The multiplication `G_der × T → G` is surjective
(`derivedMaximalTorusProductSurjectivity`), so is the central isogeny `G_sc → G_der`, and `K` is
algebraically closed. -/
theorem exists_coverPoints_mul_torusPoints [CharZero F]
    (a : AlgebraicFundamentalGroup.Choice F G) (g : affinePoints G (CommAlgCat.of F K)) :
    ∃ (h : affinePoints a.cover (CommAlgCat.of F K))
      (t : affinePoints a.torus.toGrp (CommAlgCat.of F K)),
      g = coverPoints F K a h * torusPoints F K a t := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have lift : ∀ {X Y : Over (Spec (CommRingCat.of F))} (f : X ⟶ Y) [LocallyOfFiniteType f.left]
      [Surjective f.left]
      (y : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K)) ⟶ Y),
      ∃ x, x ≫ f = y := by
    intro X Y f _ _ y
    obtain ⟨p, hp⟩ := AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_surjective
      (Ω := K) f.left y.left
    refine ⟨Over.homMk p ?_, Over.OverMorphism.ext hp⟩
    rw [← Over.w f, ← Category.assoc, hp, Over.w y]
  have : Surjective (subgroupProductMap a.derivedInclusion a.inclusion).left :=
    derivedMaximalTorusProductSurjectivity F G a.derived a.torus a.derivedInclusion a.inclusion
      a.isCover.isConnectedReductive a.isCover.isDerivedSubgroup a.isMaximal
  have : LocallyOfFiniteType (subgroupProductMap a.derivedInclusion a.inclusion).left := by
    have : Smooth a.derived.X.hom :=
      a.isCover.isSimplyConnectedCover.isSemisimple.isConnectedReductive.smooth
    have : Smooth a.torus.toGrp.X.hom := a.isMaximal.1.smooth
    have : LocallyOfFiniteType
        ((subgroupProductMap a.derivedInclusion a.inclusion).left ≫ G.X.hom) := by
      rw [Over.w, Over.tensorObj_hom]
      infer_instance
    exact locallyOfFiniteType_of_comp _ G.X.hom
  obtain ⟨x, hx⟩ := lift (subgroupProductMap a.derivedInclusion a.inclusion) g
  have hπ := a.isCover.isSimplyConnectedCover.isCentralIsogeny
  have := hπ.surjective
  have := hπ.locallyOfFinitePresentation
  obtain ⟨w, hw⟩ := lift a.covering.hom.hom (x ≫ CartesianMonoidalCategory.fst _ _)
  refine ⟨w, x ≫ CartesianMonoidalCategory.snd _ _, ?_⟩
  change g = w ≫ (a.covering ≫ a.derivedInclusion).hom.hom *
    (x ≫ CartesianMonoidalCategory.snd _ _) ≫ a.inclusion.hom.hom
  rw [← hx, subgroupProductMap, MonObj.comp_mul, Grp.comp_hom_hom, ← Category.assoc w, hw,
    Category.assoc, Category.assoc]

end

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F]
  [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
  (v : AbsoluteValue F ℝ)

/-- The image in `G(K)` of the `F`-point `c.imageInG` is the image of the point `c.image` of
`T(K)`. -/
theorem extend_imageInG (c : QuasiSplitChoice F K L G H) :
    GaloisPoint.extend F K G c.imageInG =
      torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
        (GaloisPoint.extend F K c.torus.toGrp c.image) :=
  DFunLike.congr_fun (affinePointsTarget_naturality c.torus.toGrp c.inclusion
    (CommAlgCat.ofHom (Algebra.ofId F K))) c.image

/-- `Δ_III₁(γ_H, γ)` is `1` at the point `γ = c.imageInG` of the choices `c` themselves, when the
centralizer of `c.image` in `G(K)` lies in `T(K)`: the class `inv(γ_H, γ)` is represented by the
trivial cocycle (`h = 1`). -/
theorem deltaIIIOne_imageInG_eq_one {γH : affinePoints H (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hcent : CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image) :
    deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.imageInG c.image c.sT = 1 := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  obtain ⟨-, -, κ, -, hκ, -⟩ := hc.deltaIIIOne
  obtain ⟨χ, hχ⟩ := exists_hom_hasSignValue_iff (K := K) _
    (choiceWithTorus a₀ c.inclusion c.isMaximal).scPreimage_isTorus κ
  let z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus.toGrp
        (CommAlgCat.of F K)) := ⟨1, fun σ τ => by simp⟩
  have hz : IsLocallyConstant z.val := IsLocallyConstant.one
  have h1 : lcClass z hz = 1 := rfl
  refine deltaIIIOneValueEq.{u} F K G _ _ _ _ 1 hcent
    ⟨lcClass z hz, κ, ⟨z, hz, ⟨1, ?_, fun σ => ?_⟩, rfl⟩, hκ, ?_⟩
  · rw [map_one, inv_one, one_mul, mul_one]
    exact extend_imageInG a₀ c
  · change scTorusPoints F K _ 1 = 1 * (σ • 1)⁻¹
    rw [map_one, smul_one, inv_one, mul_one]
  · rw [hχ, h1, map_one, inv_one]

/-- At the point `c.imageInG` of the choices `c`, `Δ_0` is the product `Δ_I Δ_II Δ_III₂ Δ_IV`
of `deltaQuasiSplitPart`, when the centralizer of `c.image` in `G(K)` lies in `T(K)`. -/
theorem deltaZero_imageInG_eq {γH : affinePoints H (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hcent : CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image) :
    deltaZero D q a₀ dsc pair s₀ sH v c.imageInG c =
      deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c := by
  unfold deltaZero deltaQuasiSplitPart
  rw [deltaIIIOne_imageInG_eq_one D q a₀ dsc dG dH ℓ pair art jH s₀ sH hc hcent, Units.val_one,
    mul_one]

/-- If the centralizer of `c.image` in `G(K)` lies in `T(K)`, then `c.imageInG` is strongly
regular, with centralizer `T(K)`. -/
theorem isStronglyRegularPoint_imageInG (c : QuasiSplitChoice F K L G H)
    (hcent : CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image) :
    IsStronglyRegularPoint F K c.imageInG := by
  refine ⟨c.torus, c.inclusion, c.isMaximal, fun g => ⟨fun h => ?_, ?_⟩⟩
  · rw [extend_imageInG a₀ c] at h
    exact hcent g h
  · rintro ⟨p, rfl⟩
    rw [extend_imageInG a₀ c]
    change affinePointsTarget _ c.inclusion _ p * affinePointsTarget _ c.inclusion _ _ =
      affinePointsTarget _ c.inclusion _ _ * affinePointsTarget _ c.inclusion _ p
    rw [← map_mul, ← map_mul, mul_comm]
end Langlands.Endoscopy.TransferFactor.Arch

end
