import Langlands.Geometry.LambdaAdicLisseChartTowers
import Langlands.Geometry.LambdaAdicRealization
import WeilConjectures.AlgebraicGeometry.RegularExtensionComparison
import WeilConjectures.AlgebraicGeometry.Sp.SpEllCoefficientTower
import WeilConjectures.CategoryTheory.ModuleObjects.Free
import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit

/-!
# Limits of standard adic quotient towers

The positive powers of the residue characteristic form a cofinal subsequence of the
maximal-ideal powers in the coefficient discrete valuation ring. On this subsequence the
rank-one reductions can be compared as cokernels of multiplication by integer powers.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite IsLocalRing
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry EtaleCoefficientUniverseLift

noncomputable section

section Quotients

variable {A : Type*} [CommRing A] (I : Ideal A)

private def quotientProjection (J : Ideal A) :
    ModuleCat.of A A ⟶ ModuleCat.of A (A ⧸ J) :=
  ModuleCat.ofHom (Ideal.Quotient.mkₐ A J).toLinearMap

private def quotientModuleTower : ℕᵒᵖ ⥤ ModuleCat A :=
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of A (A ⧸ I ^ (n + 1))) fun n ↦
    ModuleCat.ofHom
      (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))).toLinearMap

private def quotientModuleCone : Cone (quotientModuleTower I) where
  pt := ModuleCat.of A A
  π := NatTrans.ofOpSequence (fun n ↦ quotientProjection (I ^ (n + 1))) (by
    intro n
    simp only [Functor.const_obj_map, quotientModuleTower,
      Functor.ofOpSequence_map_homOfLE_succ]
    apply ModuleCat.hom_ext
    ext
    rfl)

private lemma primePower_apply (ℓ k : ℕ) (a : A) :
    (((ℓ : ℤ) ^ k) • 𝟙 (ModuleCat.of A A)) a = (ℓ : A) ^ k * a := by
  change ((ℓ : ℤ) ^ k) • a = _
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]

private lemma quotientProjection_annihilated {J : Ideal A} {ℓ k : ℕ}
    (hJ : J = Ideal.span {(ℓ : A) ^ k}) :
    ((ℓ : ℤ) ^ k • 𝟙 (ModuleCat.of A A)) ≫ quotientProjection J = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun a ↦ ?_
  change Ideal.Quotient.mk J ((((ℓ : ℤ) ^ k) • 𝟙 (ModuleCat.of A A)) a) = 0
  rw [primePower_apply, Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

private def quotientProjection_isCokernel {J : Ideal A} {ℓ k : ℕ}
    (hJ : J = Ideal.span {(ℓ : A) ^ k}) :
    IsColimit (CokernelCofork.ofπ (quotientProjection J) (quotientProjection_annihilated hJ)) := by
  let S := ShortComplex.mk _ _ (quotientProjection_annihilated hJ)
  haveI : Epi (quotientProjection J) :=
    (ModuleCat.epi_iff_surjective _).2 Ideal.Quotient.mk_surjective
  have hS : S.Exact := (ShortComplex.moduleCat_exact_iff S).2 (by
    intro a ha
    change Ideal.Quotient.mk J a = 0 at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, (primePower_apply ℓ k b).trans hb.symm⟩)
  exact hS.gIsCokernel

end Quotients

section Cofinality

variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
variable (ℓ : ℕ) [Fact ℓ.Prime]

private lemma exists_ramificationExponent (hℓ : ℓ = ringChar (ResidueField 𝒪)) :
    ∃ e : ℕ, 0 < e ∧ Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪 ^ e := by
  have hnonzero : (ℓ : 𝒪) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hmem : (ℓ : 𝒪) ∈ maximalIdeal 𝒪 := by
    rw [← residue_eq_zero_iff, map_natCast, hℓ]
    exact CharP.cast_eq_zero _ _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (s := Ideal.span {(ℓ : 𝒪)}) (by simpa using hnonzero) hϖ
  rw [← Ideal.span_singleton_pow, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
    at he
  refine ⟨e, Nat.pos_of_ne_zero ?_, he⟩
  rintro rfl
  have hle : Ideal.span {(ℓ : 𝒪)} ≤ maximalIdeal 𝒪 :=
    (maximalIdeal 𝒪).span_singleton_le_iff_mem.mpr hmem
  rw [he, pow_zero, Ideal.one_eq_top] at hle
  exact (maximalIdeal.isMaximal 𝒪).ne_top (top_le_iff.mp hle)

end Cofinality

private def ramificationIndex (e n : ℕ) : ℕ := e * (n + 1) - 1

private lemma ramificationIndex_strictMono {e : ℕ} (he : 0 < e) :
    StrictMono (ramificationIndex e) := by
  intro a b hab
  have hlt : e * (a + 1) < e * (b + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hab) he
  have hpos : 0 < e * (a + 1) := Nat.mul_pos he (Nat.succ_pos a)
  unfold ramificationIndex
  omega

private def ramificationSubsequence {e : ℕ} (he : 0 < e) : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (ramificationIndex_strictMono he).monotone.functor.op

private instance ramificationSubsequence_initial {e : ℕ} (he : 0 < e) :
    (ramificationSubsequence he).Initial := by
  let : (ramificationSubsequence he).Full :=
    ⟨fun {a b} f ↦ ⟨(homOfLE ((ramificationIndex_strictMono he).le_iff_le.mp
      (leOfHom f.unop))).op, Subsingleton.elim _ _⟩⟩
  apply Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
  intro d
  use d
  refine ⟨(homOfLE (show d.unop ≤ ramificationIndex e d.unop from ?_)).op⟩
  have hle : d.unop + 1 ≤ e * (d.unop + 1) := by
    simpa using Nat.mul_le_mul_right (d.unop + 1) (show 1 ≤ e from he)
  unfold ramificationIndex
  omega

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
variable (P : CoefficientPresentation ℓ 𝒪 K) (X : Scheme.{u})

private def coefficientLiftRingEquiv :
    ULift.{u + 1} (PadicAlgCl.integers ℓ P.stage.1) ≃+* LiftRing 𝒪 :=
  (ULift.ringEquiv.trans P.integerEquiv.symm).trans ULift.ringEquiv.symm

/-- Convert pro-étale sheaves of lifted modules to modules over the integral ring object. -/
def proEtaleIntegralExtension :
    Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (LiftRing 𝒪)) ⥤
      Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X) :=
  sheafCompose _ (ModuleCat.restrictScalars (coefficientLiftRingEquiv P).toRingHom) ⋙
    (Sheaf.modConstRingSheafEquivalence _ _).inverse ⋙
    Mod.extendScalars (discreteToIntegral P X)

private def constantIntegralExtension :=
  constantSheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (LiftRing 𝒪)) ⋙
    proEtaleIntegralExtension P X

private instance : PreservesColimitsOfSize.{0, 0} (constantIntegralExtension P X) := by
  unfold constantIntegralExtension proEtaleIntegralExtension constantSheaf
  have : (ModuleCat.restrictScalars.{u + 1} (coefficientLiftRingEquiv P).toRingHom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (coefficientLiftRingEquiv P)
  have := isEquivalence_sheafCompose_of_isEquivalence (Scheme.ProEt.topology X)
    (ModuleCat.restrictScalars.{u + 1} (coefficientLiftRingEquiv P).toRingHom)
  infer_instance

private instance : (constantIntegralExtension P X).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (constantIntegralExtension P X)
  exact Functor.additive_of_preservesBinaryBiproducts _

private def constantIntegralExtension_regularIso :
    (constantIntegralExtension P X).obj (ModuleCat.of (LiftRing 𝒪) (LiftRing 𝒪)) ≅
      Mod.regular (integralRing P X) := by
  let J := Scheme.ProEt.topology X
  let T := ULift.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)
  let e := coefficientLiftRingEquiv P
  let F := ModuleCat.restrictScalars e.toRingHom
  haveI : F.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  let E := Sheaf.modConstRingSheafEquivalence J T
  let a := (constantCommuteCompose J F).app (ModuleCat.of (LiftRing 𝒪) (LiftRing 𝒪)) ≪≫
    (constantSheaf J _).mapIso (ModuleCat.restrictScalarsIsoOfEquiv e) ≪≫
    (Functor.Monoidal.εIso (constantSheaf J (ModuleCat.{u + 1} T))).symm
  let b := E.inverse.mapIso (Sheaf.modToSheafModuleUnitIso J T).symm ≪≫
    E.unitIso.symm.app (𝟙_ _)
  exact (Mod.extendScalars (discreteToIntegral P X)).mapIso (E.inverse.mapIso a ≪≫ b) ≪≫
    Mod.regularExtensionIso (discreteToIntegral P X)

private lemma spEllCoefficientProjection_annihilated (n : ℕ) :
    ((ℓ : ℤ) ^ (n + 1) • 𝟙 (Mod.regular (integralRing P X))) ≫
      ProEtale.spEllCoefficientProjection X ℓ P.stage n = 0 := by
  let U : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X) ⥤
      Sheaf (Scheme.ProEt.topology X) Ab.{u + 1} := Mod.forget (integralRing P X)
  apply U.map_injective
  rw [Functor.map_comp, Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
  exact ProEtale.zsmul_id_comp_integersModPowReduction X ℓ P.stage.1 (n + 1)

private def spEllCoefficientProjection_isCokernel (n : ℕ) :
    IsColimit (CokernelCofork.ofπ (ProEtale.spEllCoefficientProjection X ℓ P.stage n)
      (spEllCoefficientProjection_annihilated P X n)) := by
  let U : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (integralRing P X) ⥤
      Sheaf (Scheme.ProEt.topology X) Ab.{u + 1} := Mod.forget (integralRing P X)
  let S := ShortComplex.mk _ _ (spEllCoefficientProjection_annihilated P X n)
  have h := ProEtale.shortExact_integersModPowReduction X ℓ P.stage.1 (n + 1)
  have hU : (S.map U).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ h
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    · simp only [S, ShortComplex.map_f, Functor.map_zsmul, CategoryTheory.Functor.map_id, Iso.refl_hom]
      let R := ProEtale.condensedRingObj.{u}
        (Profinite.padicIntegersRingObj.{u} ℓ P.stage.1) X
      let f : R ⟶ R := (ℓ : ℤ) ^ (n + 1) • 𝟙 R
      change 𝟙 R ≫ f = f ≫ 𝟙 R
      exact (Category.id_comp f).trans (Category.comp_id f).symm
    · rfl
  haveI : Epi S.g := U.epi_of_epi_map (f := S.g) (by exact hU.epi_g)
  exact (U.reflects_exact_of_faithful S hU.exact).gIsCokernel

section RankOne

variable [IsLocalRing 𝒪]

private abbrev liftedMaximalIdeal (R : Type u) [CommRing R] [IsLocalRing R] : Ideal (LiftRing R) :=
  Ideal.uliftIdeal (maximalIdeal R)

local notation "I" => liftedMaximalIdeal 𝒪

omit [Fact ℓ.Prime] in
private lemma liftedMaximalIdeal_subsequence_pow_eq {e : ℕ} (he : 0 < e)
    (hpow : Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪 ^ e) (n : ℕ) :
    I ^ (ramificationIndex e n + 1) = Ideal.span {(ℓ : LiftRing 𝒪) ^ (n + 1)} := by
  have h := congrArg (Ideal.map (ULift.ringEquiv.symm : 𝒪 ≃+* LiftRing 𝒪)) hpow
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_pow] at h
  change Ideal.span {(ℓ : LiftRing 𝒪)} = I ^ e at h
  rw [ramificationIndex, Nat.sub_add_cancel (Nat.mul_pos he (Nat.succ_pos n)),
    pow_mul, ← h, Ideal.span_singleton_pow]

private def rankOneStageCofork {e : ℕ} (he : 0 < e)
    (hpow : Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪 ^ e) (n : ℕ) :
    CokernelCofork ((constantIntegralExtension P X).map
      ((ℓ : ℤ) ^ (n + 1) • 𝟙 (ModuleCat.of (LiftRing 𝒪) (LiftRing 𝒪)))) :=
  CokernelCofork.ofπ ((constantIntegralExtension P X).map
    (quotientProjection (I ^ (ramificationIndex e n + 1))))
    (by rw [← Functor.map_comp,
      quotientProjection_annihilated (liftedMaximalIdeal_subsequence_pow_eq he hpow n),
      Functor.map_zero])

private def rankOneStageCofork_isColimit {e : ℕ} (he : 0 < e)
    (hpow : Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪 ^ e) (n : ℕ) :
    IsColimit (rankOneStageCofork P X he hpow n) :=
  isColimitCoforkMapOfIsColimit' _ _ (quotientProjection_isCokernel
    (liftedMaximalIdeal_subsequence_pow_eq he hpow n))

private def rankOneStageArrowIso (n : ℕ) :
    Arrow.mk ((constantIntegralExtension P X).map
      ((ℓ : ℤ) ^ (n + 1) • 𝟙 (ModuleCat.of (LiftRing 𝒪) (LiftRing 𝒪)))) ≅
    Arrow.mk ((ℓ : ℤ) ^ (n + 1) • 𝟙 (Mod.regular (integralRing P X))) :=
  Arrow.isoMk (constantIntegralExtension_regularIso P X) (constantIntegralExtension_regularIso P X)
    (by
      change _ ≫ (_ • 𝟙 _) = (constantIntegralExtension P X).map (_ • 𝟙 _) ≫ _
      rw [Functor.map_zsmul, CategoryTheory.Functor.map_id, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp]
      let g := (constantIntegralExtension_regularIso P X).hom
      exact congrArg (fun f ↦ (ℓ : ℤ) ^ (n + 1) • f)
        ((Category.comp_id g).trans (Category.id_comp g).symm))

private def rankOneStageIso {e : ℕ} (he : 0 < e)
    (hpow : Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪 ^ e) (n : ℕ) :
    (ramificationSubsequence he ⋙ quotientModuleTower I ⋙ constantIntegralExtension P X).obj
      (op n) ≅ (ProEtale.spEllCoefficientSystem X ℓ P.stage).obj (op n) :=
  CokernelCofork.mapIsoOfIsColimit (rankOneStageCofork_isColimit P X he hpow n)
    (spEllCoefficientProjection_isCokernel P X n) (rankOneStageArrowIso P X n)

private lemma rankOneStageIso_projection {e : ℕ} (he : 0 < e)
    (hpow : Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪 ^ e) (n : ℕ) :
    (constantIntegralExtension P X).map ((quotientModuleCone I).π.app (op (ramificationIndex e n))) ≫
      (rankOneStageIso P X he hpow n).hom =
    (constantIntegralExtension_regularIso P X).hom ≫
      ProEtale.spEllCoefficientProjection X ℓ P.stage n := by
  exact CokernelCofork.π_mapOfIsColimit (rankOneStageCofork_isColimit P X he hpow n)
    (CokernelCofork.ofπ _ (spEllCoefficientProjection_annihilated P X n))
    (rankOneStageArrowIso P X n).hom

set_option backward.isDefEq.respectTransparency false in
private def rankOneSubsequenceIso {e : ℕ} (he : 0 < e)
    (hpow : Ideal.span {(ℓ : 𝒪)} = maximalIdeal 𝒪 ^ e) :
    ramificationSubsequence he ⋙ quotientModuleTower I ⋙ constantIntegralExtension P X ≅
      ProEtale.spEllCoefficientSystem X ℓ P.stage := by
  let c := ((constantIntegralExtension P X).mapCone (quotientModuleCone I)).whisker
    (ramificationSubsequence he)
  let d := ProEtale.spEllCoefficientCone X ℓ P.stage
  have h (n : ℕᵒᵖ) : c.π.app n ≫ (rankOneStageIso P X he hpow n.unop).hom =
      (constantIntegralExtension_regularIso P X).hom ≫ d.π.app n :=
    rankOneStageIso_projection P X he hpow n.unop
  refine NatIso.ofComponents (fun n ↦ rankOneStageIso P X he hpow n.unop) (fun {a b} f ↦ ?_)
  apply Cofork.IsColimit.hom_ext (rankOneStageCofork_isColimit P X he hpow a.unop)
  change c.π.app a ≫ _ = c.π.app a ≫ _
  rw [← Category.assoc, c.w, h, ← Category.assoc, h, Category.assoc, d.w]

end RankOne

private def rankOneLimitIso [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    (hℓ : ℓ = ringChar (ResidueField 𝒪)) :
    limit (quotientModuleTower (liftedMaximalIdeal 𝒪) ⋙ constantIntegralExtension P X) ≅
      Mod.regular (integralRing P X) := by
  let e := Classical.choose (exists_ramificationExponent ℓ hℓ)
  have he := (Classical.choose_spec (exists_ramificationExponent ℓ hℓ)).1
  have hpow := (Classical.choose_spec (exists_ramificationExponent ℓ hℓ)).2
  let d := Classical.choice (ProEtale.spEllCoefficientCone_isLimit X ℓ P.stage)
  exact (Functor.Initial.limitIso (ramificationSubsequence he) _).symm ≪≫
    HasLimit.isoOfNatIso (rankOneSubsequenceIso P X he hpow) ≪≫
    (limit.isLimit _).conePointUniqueUpToIso d

section FiniteRank

variable {A : Type*} [CommRing A] [IsLocalRing A] (I : Ideal A) (r : ℕ)

private def freeQuotientModuleTower : ℕᵒᵖ ⥤ ModuleCat A :=
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of A (Fin r → A ⧸ I ^ (n + 1))) fun n ↦
    ModuleCat.ofHom (I.powQuotientReduction r n)

private def freeQuotientModuleProjection (i : Fin r) :
    freeQuotientModuleTower I r ⟶ quotientModuleTower I :=
  NatTrans.ofOpSequence (fun _ ↦ ModuleCat.ofHom (LinearMap.proj i)) (by
    intro n
    simp only [freeQuotientModuleTower, quotientModuleTower, Functor.ofOpSequence_map_homOfLE_succ]
    rfl)

private def freeQuotientModuleFan :
    Fan (fun _ : Fin r ↦ quotientModuleTower I) :=
  Fan.mk (freeQuotientModuleTower I r) (freeQuotientModuleProjection I r)

private def freeQuotientModuleFan_isLimit : IsLimit (freeQuotientModuleFan I r) := by
  refine evaluationJointlyReflectsLimits _ fun n ↦ ?_
  refine (isLimitMapConeFanMkEquiv ((evaluation ℕᵒᵖ (ModuleCat A)).obj n)
    (fun _ : Fin r ↦ quotientModuleTower I) (freeQuotientModuleProjection I r)).symm ?_
  refine Fan.IsLimit.mk _ (fun s ↦ ModuleCat.ofHom (LinearMap.pi fun i ↦ (s.proj i).hom)) ?_ ?_
  · intro s i
    rfl
  · intro s m hm
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    exact congrArg (fun g : s.pt ⟶ (quotientModuleTower I).obj n ↦ g x) (hm i)

end FiniteRank

section LiftedTower

variable [IsLocalRing 𝒪]

local instance : IsLocalRing (LiftRing 𝒪) :=
  let e : 𝒪 ≃+* LiftRing 𝒪 := ULift.ringEquiv.symm
  IsLocalRing.of_surjective' e.toRingHom e.surjective

private def liftedQuotientTowerIso (r : ℕ) :
    liftedQuotientTower 𝒪 X r ≅
      freeQuotientModuleTower (liftedMaximalIdeal 𝒪) r ⋙ constantSheaf (Scheme.ProEt.topology X) _ := by
  let τ : liftedQuotientTower 𝒪 X r ⟶
      freeQuotientModuleTower (liftedMaximalIdeal 𝒪) r ⋙ constantSheaf (Scheme.ProEt.topology X) _ :=
    NatTrans.ofOpSequence (fun _ ↦ 𝟙 _) (by
      intro n
      simp only [liftedQuotientTower, freeQuotientModuleTower, Functor.comp_map,
        Functor.ofOpSequence_map_homOfLE_succ]
      let f := (constantSheaf (Scheme.ProEt.topology X) _).map
        (ModuleCat.ofHom ((liftedMaximalIdeal 𝒪).powQuotientReduction r n))
      change f ≫ 𝟙 _ = 𝟙 _ ≫ f
      exact (Category.comp_id f).trans (Category.id_comp f).symm)
  haveI (n : ℕᵒᵖ) : IsIso (τ.app n) := by
    change IsIso (𝟙 ((liftedQuotientTower 𝒪 X r).obj n))
    infer_instance
  haveI : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact asIso τ

end LiftedTower

/-- Extending the standard quotient tower to condensed integral coefficients and taking its
inverse limit gives a finite free module. -/
theorem isFree_limit_liftedQuotientTower [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    (hℓ : ℓ = ringChar (ResidueField 𝒪)) (r : ℕ) :
    Mod.IsFree (integralRing P X)
      (limit (liftedQuotientTower 𝒪 X r ⋙ proEtaleIntegralExtension P X)) := by
  let e : 𝒪 ≃+* LiftRing 𝒪 := ULift.ringEquiv.symm
  let : IsLocalRing (LiftRing 𝒪) := IsLocalRing.of_surjective' e.toRingHom e.surjective
  let I := liftedMaximalIdeal 𝒪
  let F := (Functor.whiskeringRight ℕᵒᵖ (ModuleCat (LiftRing 𝒪)) _).obj
    (constantIntegralExtension P X) ⋙ lim
  let h := isLimitFanMkObjOfIsLimit F (fun _ : Fin r ↦ quotientModuleTower I)
    (freeQuotientModuleProjection I r) (freeQuotientModuleFan_isLimit I r)
  exact ⟨r, ⟨HasLimit.isoOfNatIso
      (Functor.isoWhiskerRight (liftedQuotientTowerIso X r) (proEtaleIntegralExtension P X)) ≪≫
    h.conePointUniqueUpToIso (biproduct.isLimit _) ≪≫
    biproduct.mapIso (fun _ : Fin r ↦ rankOneLimitIso P X hℓ)⟩⟩

end

end Langlands.Geometry.LambdaAdicRealization
