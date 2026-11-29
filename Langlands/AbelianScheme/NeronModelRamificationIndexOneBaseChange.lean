import Langlands.AbelianScheme.NeronModelRamificationIndexOneBaseChangeStatement
import Langlands.AbelianScheme.ProperDvrModel
import Langlands.AbelianScheme.WeakNeronMappingPropertyOfPointExtension
import Langlands.AlgebraicGeometry.DvrSmootheningProof
import Langlands.AlgebraicGeometry.RamificationIndexOneTower
import Langlands.AnthropicFLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj

/-! # Néron models and base change of ramification index one -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NeronModelInfra

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry Langlands.AbelianScheme.WeakNeronPointExtension

namespace NeronRamificationIndexOne

/-- A homomorphism of discrete valuation rings under which the maximal ideal of the source
generates the maximal ideal of the target is injective. -/
theorem algebraMap_injective_of_map_maximalIdeal (R O : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra R O] (h : (maximalIdeal R).map (algebraMap R O) = maximalIdeal O) :
    Function.Injective (algebraMap R O) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker
  have hmax : (RingHom.ker (algebraMap R O)).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hker (RingHom.ker_isPrime _)
  have hle : maximalIdeal R ≤ RingHom.ker (algebraMap R O) :=
    (IsLocalRing.eq_maximalIdeal hmax).ge
  have hbot : (maximalIdeal R).map (algebraMap R O) = ⊥ :=
    (Ideal.map_eq_bot_iff_le_ker _).mpr hle
  exact IsDiscreteValuationRing.not_a_field O (h.symm.trans hbot)

variable {V K : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K]

/-- Given smoothenings over discrete valuation rings, every point of a Néron model with
values in the fraction field of a discrete valuation ring of ramification index one, lying
over the generic point of that ring, extends to a point with values in the ring. -/
theorem pointExtension_of_smoothening (hS : DvrSmootheningStatement.{u})
    {B : AbelianScheme (Spec (CommRingCat.of K))} (N : NeronModel V K B) :
    RamificationIndexOnePointExtension V N.group.X.hom := by
  intro O _ _ _ _ _ hram F _ _ _ a ha
  let n := N.group.X.hom
  let sp := specGenericFibreInclusion V K
  -- The point `a` lies over the generic point of `Spec V`.
  have hinj : Function.Injective ((algebraMap O F).comp (algebraMap V O)) :=
    (IsFractionRing.injective O F).comp (algebraMap_injective_of_map_maximalIdeal V O hram.1)
  let γ : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (IsFractionRing.lift hinj))
  have hγ : γ ≫ sp = a ≫ n := by
    change _ = a ≫ N.group.X.hom
    rw [ha]
    simp only [γ, sp, specGenericFibreInclusion_eq]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact IsFractionRing.lift_algebraMap hinj x
  let aK : Spec (CommRingCat.of F) ⟶ pullback n sp := pullback.lift a γ hγ.symm
  -- Transport to the generic fibre of the proper flat model.
  let e : pullback n sp ⟶ B.X.left := CommGroupScheme.hom N.genericIso.inv
  let e' : B.X.left ⟶ pullback n sp := CommGroupScheme.hom N.genericIso.hom
  have he : e ≫ B.X.hom = pullback.snd n sp :=
    Over.w (CommGroupScheme.groupHom N.genericIso.inv).hom.hom
  have he' : e' ≫ pullback.snd n sp = B.X.hom :=
    Over.w (CommGroupScheme.groupHom N.genericIso.hom).hom.hom
  have hee' : e ≫ e' = 𝟙 _ := by
    change CommGroupScheme.hom _ ≫ CommGroupScheme.hom _ = _
    rw [← CommGroupScheme.hom_comp, N.genericIso.inv_hom_id, CommGroupScheme.hom_id]
    rfl
  let M := properDvrModel V K B
  have hM : IsPullback M.genericInclusion B.X.hom M.toBase sp := M.genericPullback
  have : IsProper M.toBase := M.proper
  let b : Spec (CommRingCat.of F) ⟶ M.carrier := aK ≫ e ≫ M.genericInclusion
  have hb : b ≫ M.toBase = Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap V O)) := by
    rw [← ha]
    simp only [b, Category.assoc, hM.w]
    rw [reassoc_of% he, pullback.lift_snd_assoc, hγ]
  -- The valuative criterion for the proper model.
  have hY : ValuativeCriterion.Existence M.toBase := by
    have h : UniversallyClosed M.toBase := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  obtain ⟨b', hb'₁, hb'₂⟩ := (hY
    { R := O
      commRing := inferInstance
      domain := inferInstance
      valuationRing := inferInstance
      K := F
      field := inferInstance
      algebra := inferInstance
      isFractionRing := inferInstance
      i₁ := b
      i₂ := Spec.map (CommRingCat.ofHom (algebraMap V O))
      commSq := ⟨hb⟩ }).exists_lift
  have hb'₁' : Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫ b' = b := hb'₁
  have hb'₂' : b' ≫ M.toBase = Spec.map (CommRingCat.ofHom (algebraMap V O)) := hb'₂
  -- The smoothening of the proper model.
  have hMlft : LocallyOfFiniteType M.toBase := inferInstance
  have hMqc : QuasiCompact M.toBase := inferInstance
  have hMsm : Smooth (pullback.snd M.toBase sp) := by
    rw [← hM.isoPullback_inv_snd]
    infer_instance
  obtain ⟨X', g, -, -, hlift⟩ := hS V K M.carrier M.toBase hMlft hMqc hMsm
  obtain ⟨U, a', hsmU, ha'⟩ := hlift O hram b' hb'₂'
  -- The Néron mapping property on the smooth open subscheme `U`.
  let t : (U : Scheme.{u}) ⟶ Spec (CommRingCat.of V) := U.ι ≫ g ≫ M.toBase
  let mU : pullback t sp ⟶ pullback (g ≫ M.toBase) sp :=
    pullback.map t sp (g ≫ M.toBase) sp U.ι (𝟙 _) (𝟙 _)
      (by simp only [t, Category.comp_id]) (by simp only [Category.comp_id, Category.id_comp])
  let mg : pullback (g ≫ M.toBase) sp ⟶ pullback M.toBase sp :=
    pullback.map (g ≫ M.toBase) sp M.toBase sp g (𝟙 _) (𝟙 _)
      (by simp only [Category.comp_id]) (by simp only [Category.comp_id, Category.id_comp])
  let u : pullback t sp ⟶ pullback n sp := mU ≫ mg ≫ hM.isoPullback.inv ≫ e'
  have hu : u ≫ pullback.snd n sp = pullback.snd t sp := by
    simp only [u, mU, mg, Category.assoc, he', hM.isoPullback_inv_snd, pullback.lift_snd,
      Category.comp_id]
  obtain ⟨ψ, hψ⟩ := (N.property.neronMapping (U : Scheme.{u}) t hsmU).2 ⟨u, hu⟩
  have hψ' : (genericFibreRestrict V K n t ψ).1 = u := congrArg Subtype.val hψ
  refine ⟨a' ≫ ψ.1, ?_, ?_⟩
  · have hc : (Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫ a') ≫ t = γ ≫ sp := by
      simp only [t]
      rw [Category.assoc, reassoc_of% ha', reassoc_of% hb'₁', hb, hγ, ha]
    let cK : Spec (CommRingCat.of F) ⟶ pullback t sp := pullback.lift _ γ hc
    have hcK : cK ≫ mU ≫ mg = aK ≫ e ≫ hM.isoPullback.hom := by
      apply pullback.hom_ext
      · simp only [cK, mU, mg, Category.assoc, hM.isoPullback_hom_fst, pullback.lift_fst,
          pullback.lift_fst_assoc]
        rw [ha', hb'₁']
      · simp only [cK, mU, mg, aK, Category.assoc, hM.isoPullback_hom_snd, pullback.lift_snd,
          Category.comp_id, he]
    have hcu : cK ≫ u = aK := by
      simp only [u]
      rw [reassoc_of% hcK]
      simp only [Iso.hom_inv_id_assoc]
      rw [hee', Category.comp_id]
    calc Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫ a' ≫ ψ.1
        = cK ≫ pullback.fst t sp ≫ ψ.1 := by
          rw [pullback.lift_fst_assoc, Category.assoc]
      _ = cK ≫ (genericFibreRestrict V K n t ψ).1 ≫ pullback.fst n sp := by
          rw [genericFibreRestrict_coe_comp_fst]
      _ = a := by rw [hψ', reassoc_of% hcu, pullback.lift_fst]
  · rw [Category.assoc, ψ.2]
    simp only [t]
    rw [reassoc_of% ha', hb'₂']

variable {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Algebra V W] [IsLocalHom (algebraMap V W)]

/-- Given smoothenings over discrete valuation rings, points of the base change `N ×_V W` of
a Néron model along an extension of ramification index one extend from fraction fields of
discrete valuation rings of ramification index one over `W`. -/
theorem pointExtension_baseChange_of_smoothening (hS : DvrSmootheningStatement.{u})
    (hmax : (maximalIdeal V).map (algebraMap V W) = maximalIdeal W)
    (hsep : Algebra.IsSeparable (ResidueField V) (ResidueField W))
    {B : AbelianScheme (Spec (CommRingCat.of K))} (N : NeronModel V K B) :
    RamificationIndexOnePointExtension W
      ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.hom := by
  intro O _ _ _ _ _ hram F _ _ _ a ha
  let n := N.group.X.hom
  let p : ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.left ⟶
      N.group.X.left := pullback.fst n (Spec.algebraMap V W)
  have hp : p ≫ n = ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.hom ≫
      Spec.algebraMap V W := pullback.condition
  let : Algebra V O := ((algebraMap W O).comp (algebraMap V W)).toAlgebra
  have : IsScalarTower V W O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap V O) :=
    inferInstanceAs (IsLocalHom ((algebraMap W O).comp (algebraMap V W)))
  have hram' : IsRamificationIndexOne V O :=
    isRamificationIndexOne_of_isScalarTower V W O hmax hsep hram
  have hVO : Spec.map (CommRingCat.ofHom (algebraMap W O)) ≫ Spec.algebraMap V W =
      Spec.map (CommRingCat.ofHom (algebraMap V O)) := by
    rw [← Spec.map_comp]
    rfl
  obtain ⟨l, hl₁, hl₂⟩ := pointExtension_of_smoothening hS N O hram' F (a ≫ p) (by
    rw [Category.assoc, hp, reassoc_of% ha, hVO])
  let l' : Spec (CommRingCat.of O) ⟶ pullback n (Spec.algebraMap V W) :=
    pullback.lift l (Spec.map (CommRingCat.ofHom (algebraMap W O))) (hl₂.trans hVO.symm)
  let a₀ : Spec (CommRingCat.of F) ⟶ pullback n (Spec.algebraMap V W) := a
  have ha₀ : a₀ ≫ pullback.snd n (Spec.algebraMap V W) =
      Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap W O)) := ha
  have hl' : Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫ l' = a₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hl₁]
      rfl
    · rw [Category.assoc, pullback.lift_snd]
      exact ha₀.symm
  exact ⟨l', hl', pullback.lift_snd _ _ _⟩

variable (L : Type u) [Field L] [Algebra W L] [IsFractionRing W L]

/-- Given smoothenings over discrete valuation rings, the base change `N ×_V W` of a Néron
model along an extension of ramification index one satisfies the Néron model property bundle
over `W`. -/
theorem neronModelPropertyBundle_baseChange_of_smoothening (hS : DvrSmootheningStatement.{u})
    (hmax : (maximalIdeal V).map (algebraMap V W) = maximalIdeal W)
    (hsep : Algebra.IsSeparable (ResidueField V) (ResidueField W))
    {B : AbelianScheme (Spec (CommRingCat.of K))} (N : NeronModel V K B) :
    NeronModelPropertyBundle W L
      ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.hom := by
  have := N.property.smooth
  have := N.property.separated
  have := N.property.locallyOfFiniteType
  have := N.property.quasiCompact
  have hsm : Smooth ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.hom := by
    change Smooth (pullback.snd N.group.X.hom (Spec.algebraMap V W))
    infer_instance
  have hsepd :
      IsSeparated ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.hom := by
    change IsSeparated (pullback.snd N.group.X.hom (Spec.algebraMap V W))
    infer_instance
  have hlft : LocallyOfFiniteType
      ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.hom := by
    change LocallyOfFiniteType (pullback.snd N.group.X.hom (Spec.algebraMap V W))
    infer_instance
  have hqc :
      QuasiCompact ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.hom := by
    change QuasiCompact (pullback.snd N.group.X.hom (Spec.algebraMap V W))
    infer_instance
  have hwk : WeakNeronMappingProperty W L
      ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X.hom :=
    weakNeronMappingProperty_of_pointExtension (K := L)
      (pointExtension_baseChange_of_smoothening hS hmax hsep N)
  exact ⟨hsm, hsepd, hlft, hqc, neronUniqueExtension_of_weakNeronMappingProperty (K := L)
    (@GoodReductionJacobian.relativeGroupLawOfGrpObj W _ _ _
      (inferInstanceAs (GrpObj ((CommGroupScheme.baseChange (Spec.algebraMap V W)).obj N.group).X)))
    hwk⟩

end NeronRamificationIndexOne

/-- **Néron models and extensions of ramification index one** (BLR 7.2/1 (ii)), assuming the
existence of smoothenings over discrete valuation rings. -/
theorem neronModelRamificationIndexOneBaseChange_of_smoothening
    (hS : DvrSmootheningStatement.{u}) : NeronModelRamificationIndexOneBaseChangeStatement.{u} :=
  fun _ _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmax hsep _ N =>
    NeronRamificationIndexOne.neronModelPropertyBundle_baseChange_of_smoothening L hS hmax hsep N

/-- Néron models of abelian varieties commute with base change along discrete valuation ring
extensions of ramification index one (BLR §7.2, Theorem 1 (ii)). -/
theorem neronModelRamificationIndexOneBaseChange :
    NeronModelRamificationIndexOneBaseChangeStatement.{u} :=
  neronModelRamificationIndexOneBaseChange_of_smoothening
    Langlands.AlgebraicGeometry.dvrSmootheningStatement

end Langlands.AbelianScheme
