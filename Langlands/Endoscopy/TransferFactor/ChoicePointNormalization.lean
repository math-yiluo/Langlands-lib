import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.TransferFactor.Whittaker
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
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
  obtain ⟨-, -, κ, -, hκ, -⟩ := hc.deltaIIIOne
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff (K := K) _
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

/-- If `c.imageInG` is `G(K)`-conjugate to a point `y` whose centralizer in `G(K)` is the group
of `K`-points of a maximal torus `iS : S → G`, then the centralizer of `c.image` lies in `T(K)`
(`centralizer_le_torusPoints_of_conj`). -/
theorem centralizerLeTorus_of_conj [Smooth G.X.hom] (c : QuasiSplitChoice F K L G H)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (iS : S.toGrp ⟶ G) (hiS : IsMaximalTorus iS)
    (x y : affinePoints G (CommAlgCat.of F K))
    (hcent : ∀ g : affinePoints G (CommAlgCat.of F K), g * y = y * g ↔
      g ∈ (affinePointsTarget S.toGrp iS (CommAlgCat.of F K)).range)
    (hx : x * y * x⁻¹ = GaloisPoint.extend F K G c.imageInG) :
    CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image :=
  centralizer_le_torusPoints_of_conj c.inclusion c.isMaximal iS hiS x y _ hcent
    (hx.trans (extend_imageInG a₀ c))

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

/-- Choices `c` admissible at `(γ_H, γ_G)` are admissible at `(γ_H, γ_G')` for every
`γ_G' ∈ G(F)` that is `G(K)`-conjugate to `γ_G`, when the centralizer of `c.image` in `G(K)` lies
in `T(K)` and `F` has characteristic zero. Only the condition on `Δ_III₁` involves the point of
`G`. An element `h ∈ G_sc(K)` with `h γ_G' h⁻¹ = c.image` comes from
`exists_coverPoints_mul_torusPoints`, and `σ ↦ h σ(h)⁻¹` is a locally constant cocycle in
`T_sc(K)` (`exists_scTorusPoints_eq_mul_inv`). -/
theorem IsQuasiSplitChoice.of_conj [CharZero F] {γH : affinePoints H (CommAlgCat.of F F)}
    {γG γG' : affinePoints G (CommAlgCat.of F F)} {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hcent : CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image)
    (x : affinePoints G (CommAlgCat.of F K))
    (hx : x * GaloisPoint.extend F K G γG' * x⁻¹ = GaloisPoint.extend F K G γG) :
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG' c := by
  refine { hc with deltaIIIOne := ?_ }
  obtain ⟨-, -, κ, ⟨-, -, ⟨h₀, hconj₀, -⟩, -⟩, hκ, -⟩ := hc.deltaIIIOne
  obtain ⟨h₁, t₁, hdec⟩ := exists_coverPoints_mul_torusPoints
    (choiceWithTorus a₀ c.inclusion c.isMaximal)
    (coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₀ * x)⁻¹
  have e : coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₁⁻¹ =
      torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) t₁ *
        (coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₀ * x) := by
    calc coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₁⁻¹
        = torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) t₁ *
            (coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₁ *
              torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) t₁)⁻¹ := by
          rw [map_inv]
          group
      _ = _ := by rw [← hdec, inv_inv]
  have hconj : coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₁⁻¹ *
      GaloisPoint.extend F K G γG' *
      (coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₁⁻¹)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
        (GaloisPoint.extend F K c.torus.toGrp c.image) := by
    rw [e]
    calc _ = torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) t₁ *
          (coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₀ *
            (x * GaloisPoint.extend F K G γG' * x⁻¹) *
            (coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₀)⁻¹) *
          (torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) t₁)⁻¹ := by group
      _ = _ := by
        rw [hx, hconj₀, ← map_inv, ← map_mul, ← map_mul, mul_comm t₁, mul_inv_cancel_right]
  have hγ : ∀ σ : K ≃ₐ[F] K,
      σ • GaloisPoint.extend F K G γG' = GaloisPoint.extend F K G γG' :=
    fun σ => GaloisPoint.conjugate_extend F K G σ γG'
  have hτ : ∀ σ : K ≃ₐ[F] K,
      σ • torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
        (GaloisPoint.extend F K c.torus.toGrp c.image) =
      torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
        (GaloisPoint.extend F K c.torus.toGrp c.image) := by
    intro σ
    rw [← extend_imageInG a₀ c]
    exact GaloisPoint.conjugate_extend F K G σ c.imageInG
  have hex : ∀ σ : K ≃ₐ[F] K, ∃ s, scTorusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
      s = h₁⁻¹ * (σ • h₁⁻¹)⁻¹ := by
    intro σ
    have hcov : coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) (σ • h₁⁻¹) =
        σ • coverPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) h₁⁻¹ := by
      change (_ ≫ h₁⁻¹) ≫ _ = _ ≫ h₁⁻¹ ≫ _
      rw [Category.assoc]
    refine exists_scTorusPoints_eq_mul_inv (choiceWithTorus a₀ c.inclusion c.isMaximal) γG'
      c.image hcent ?_ hconj
    rw [hcov, ← hγ σ, ← smul_inv', ← smul_mul', ← smul_mul', hconj, hτ σ]
  choose zf hzf using hex
  let z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus.toGrp
        (CommAlgCat.of F K)) :=
    ⟨zf, fun σ τ => by
      apply scTorusPoints_injective F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
      rw [map_mul, scTorusPoints_smul, hzf, hzf, hzf, smul_mul', smul_inv', mul_smul]
      simp only [smul_inv', inv_inv]
      group⟩
  have hz : IsLocallyConstant z.val := by
    refine IsLocallyConstant.desc _
      (scTorusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)) ?_
      (scTorusPoints_injective F K (choiceWithTorus a₀ c.inclusion c.isMaximal))
    have : (scTorusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)) ∘ z.val =
        (fun y => h₁⁻¹ * y⁻¹) ∘ (fun σ : K ≃ₐ[F] K => σ • h₁⁻¹) := funext hzf
    rw [this]
    exact (LocalDuality.InnerFormGalois.isLocallyConstant_smul h₁⁻¹).comp _
  have hzf' : ∀ σ : K ≃ₐ[F] K, scTorusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
      (z.val σ) = h₁⁻¹ * (σ • h₁⁻¹)⁻¹ := hzf
  have hinv : IsInvariantClass F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG' c.image
      (lcClass z hz) := ⟨z, hz, ⟨h₁⁻¹, hconj, hzf'⟩, rfl⟩
  exact exists_isDeltaIIIOneValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG' c.image
    c.sT _ hinv κ hκ

end Langlands.Endoscopy.TransferFactor
