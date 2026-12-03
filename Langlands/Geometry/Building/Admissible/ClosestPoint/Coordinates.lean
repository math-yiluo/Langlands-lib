import Langlands.Geometry.Building.Admissible.IntegerAdapted
import Langlands.Geometry.Building.CentralIsogenyTranslation
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.Geometry.Building.Admissible.SplitAdaptedChart

/-! # Enlarged apartment coordinates for compatible tori -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.BruhatTits

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (B : IntegerValuationBuildingData v G) {B' : IntegerValuationBuildingData v H}

/-- A reduced chart coordinate and a prescribed central coordinate determine an enlarged point. -/
theorem enlargedTranslatedApartmentMap_mk (g : rationalPoints G) (a : B.Apartment)
    (c : EnlargedCentral v G) :
    B.enlargedTranslatedApartmentMap g (a, g⁻¹ • c) = (g • B.apartmentMap a, c) :=
  Prod.ext rfl (smul_inv_smul _ _)

theorem enlargedTranslation_snd_apply (w : V B.S) (χ : rationalCharacters G) :
    EnlargedCentral.equiv v G (B.enlargedTranslation w).2 χ =
      eval B.S (Cartan.characterRestriction B.i χ) w := rfl

/-- A central split component factors through the maximal split torus of the chart. -/
theorem exists_splitComponent_factor {A : CommGroupScheme (Spec (CommRingCat.of k))}
    {a : A.toGrp ⟶ G} (ha : IsSplitComponent a) :
    ∃ jA : A ⟶ B.S, CommGroupScheme.groupHom jA ≫ B.i = a := by
  obtain ⟨jA, hjA⟩ := ha.isCentralSplitTorus.exists_factor_of_isMaximalSplitTorus
    (j := 𝟙 G) (IsClosedSubgroup.of_iso (Iso.refl G)) (t := B.i)
    (by simpa only [Category.comp_id] using B.isMaximalSplitTorus)
  exact ⟨Additive.ofMul jA, hjA⟩

/-- A split component supplies every central displacement in the kernel of the reduced quotient. -/
theorem enlargedTranslation_surjective {A : CommGroupScheme (Spec (CommRingCat.of k))}
    {a : A.toGrp ⟶ G} (ha : IsSplitComponent a) :
    Function.Surjective B.enlargedTranslation := by
  let := B.isConnectedReductive.smooth
  obtain ⟨jA, hjA⟩ := B.exists_splitComponent_factor ha
  obtain ⟨hinj, hindex⟩ := characterRestriction k G B.isConnectedReductive A a ha
  let := hindex
  let L := Cartan.restrictionEvaluationEquiv ha.isCentralSplitTorus.1.1 a hinj
  rintro ⟨d, c⟩
  obtain ⟨w, hw⟩ := (rootAnnihilator B.i).mkQ_surjective d
  obtain ⟨z, hz⟩ := L.surjective (EnlargedCentral.equiv v G (c - (B.enlargedTranslation w).2))
  have hr : (B.enlargedTranslation (cocharacterMapReal jA z)).1 = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).2
    rw [mem_rootAnnihilator]
    intro χ hχ
    rw [eval_cocharacterMapReal, root_restrict_eq_zero_of_isCentral B.i jA
      ha.isCentralSplitTorus.1.1 (hjA.symm ▸ ha.isCentralSplitTorus.2) hχ, eval_zero_char]
  have hc : (B.enlargedTranslation (cocharacterMapReal jA z)).2 =
      c - (B.enlargedTranslation w).2 := by
    apply (EnlargedCentral.equiv v G).injective
    rw [← hz]
    apply AddMonoidHom.ext
    intro χ
    rw [B.enlargedTranslation_snd_apply, eval_cocharacterMapReal]
    change eval A (jA ≫ Cartan.characterRestriction B.i χ) z =
      eval A (Cartan.characterRestriction a χ) z
    congr 2
    rw [← hjA]
    rfl
  refine ⟨w + cocharacterMapReal jA z, Prod.ext ?_ ?_⟩
  · rw [map_add, Prod.fst_add, hr, add_zero]
    exact hw
  · rw [map_add, Prod.snd_add, hc]
    abel

/-- A cocharacter evaluated at a field unit acts through the centralizer normalizer map. -/
def cocharacterNormalizer (ν : cocharacterLattice B.S) (t : kˣ) : normalizerPoints B.i :=
  B.centralizer.toNormalizer (B.cocharacterCentralizerPoint ν t)

theorem coe_cocharacterNormalizer (ν : cocharacterLattice B.S) (t : kˣ) :
    (B.cocharacterNormalizer ν t : rationalPoints G) =
      rationalPoints.map B.i (CocharacterUniformizer.cocharacterPoints k B.S ν t) := by
  rw [cocharacterNormalizer, CentralizerDatum.toNormalizer, coe_centralizerToNormalizer,
    cocharacterCentralizerPoint]
  let tS := CocharacterUniformizer.cocharacterPoints k B.S ν t
  have h := congrArg (fun q : B.S.toGrp ⟶ G => rationalPoints.map q tS) B.centralizer.comp_eq
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h

/-- The valuation of the unit gives the translation on both factors of the enlarged apartment. -/
theorem cocharacterNormalizer_smul_enlargedApartment
    (ν : cocharacterLattice B.S) (t : kˣ) (x : B.EnlargedApartment) :
    B.cocharacterNormalizer ν t • x =
      B.enlargedTranslation ((-IntegerValuation.order v t) ⊗ₜ[ℤ] ν) +ᵥ x := by
  apply Prod.ext
  · change B.centralizer.toNormalizer (B.cocharacterCentralizerPoint ν t) • x.1 =
      (Submodule.Quotient.mk ((-IntegerValuation.order v t) ⊗ₜ[ℤ] ν) : TranslationSpace B.i) +ᵥ x.1
    rw [B.isOmegaCompatible.smul_eq_vadd, B.translation_cocharacterCentralizerPoint]
  · apply (EnlargedCentral.equiv v G).injective
    apply AddMonoidHom.ext
    intro χ
    change EnlargedCentral.equiv v G ((B.cocharacterNormalizer ν t : rationalPoints G) • x.2) χ =
      EnlargedCentral.equiv v G
        ((B.enlargedTranslation ((-IntegerValuation.order v t) ⊗ₜ[ℤ] ν)).2 + x.2) χ
    rw [EnlargedCentral.smul_apply, B.coe_cocharacterNormalizer,
      ← rationalCharacterEval_characterRestrict, map_add, AddMonoidHom.add_apply,
      B.enlargedTranslation_snd_apply, eval_tmul]
    have he := CocharacterUniformizer.rationalCharacterEval_cocharacterPoints k B.S
      (Cartan.characterRestriction B.i χ) ν t
    simp only [Cartan.characterRestriction, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply] at he
    let m : ℤ := latticePairing B.S (Cartan.characterRestriction B.i χ) ν
    change _ - IntegerValuation.order v (rationalCharacterEval (characterRestrict B.i χ)
      (CocharacterUniformizer.cocharacterPoints k B.S ν t)) = -IntegerValuation.order v t * (m : ℝ) + _
    rw [he]
    have ho : IntegerValuation.order v (t ^ m) = IntegerValuation.order v t * (m : ℝ) := by
      simp only [IntegerValuation.order, map_zpow, toAdd_zpow]
      change ((m * ((IntegerValuation.orderUnits v t).toAdd : ℤ) : ℤ) : ℝ) = _
      exact (Int.cast_mul m _).trans (mul_comm _ _)
    change _ - IntegerValuation.order v (t ^ m) = _
    rw [ho]
    ring

theorem cocharacterNormalizer_smul_translate (ν : cocharacterLattice B.S) (t : kˣ)
    (ht : -IntegerValuation.order v t = 1) (w : V B.S) (x₀ : B.EnlargedApartment) :
    B.cocharacterNormalizer ν t • (B.enlargedTranslation w +ᵥ x₀) =
      B.enlargedTranslation (w + 1 ⊗ₜ[ℤ] ν) +ᵥ x₀ := by
  rw [B.cocharacterNormalizer_smul_enlargedApartment, ht, ← add_vadd, ← map_add,
    add_comm (1 ⊗ₜ[ℤ] ν)]

variable {B} {f : G ⟶ H} {g : rationalPoints G} {h : rationalPoints H} {φ : B.S ⟶ B'.S}

/-- A chart torus map carries evaluated cocharacters to the corresponding evaluated
cocharacters, with the conjugations of the two charts. -/
theorem IsChartTorusMap.map_cocharacterNormalizer (ht : IsChartTorusMap B B' f g h φ)
    (ν : cocharacterLattice B.S) (t : kˣ) :
    rationalPoints.map f (g * (B.cocharacterNormalizer ν t : rationalPoints G) * g⁻¹) =
      h * (B'.cocharacterNormalizer (ν ≫ φ) t : rationalPoints H) * h⁻¹ := by
  let z := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm t
  have hpts := congrArg (fun a : B.S.toGrp ⟶ H =>
    rationalPoints.map a (rationalPoints.map (CommGroupScheme.groupHom ν) z)) ht
  rw [B.coe_cocharacterNormalizer, B'.coe_cocharacterNormalizer]
  change rationalPoints.map f
      (g * rationalPoints.map B.i (rationalPoints.map (CommGroupScheme.groupHom ν) z) * g⁻¹) =
    h * rationalPoints.map B'.i (rationalPoints.map (CommGroupScheme.groupHom (ν ≫ φ)) z) * h⁻¹
  rw [show CommGroupScheme.groupHom (ν ≫ φ) =
    CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom φ from rfl, rationalPoints.map_comp_apply]
  simpa only [IsChartTorusMap, rationalPoints.map_comp_apply, rationalPoints_map_innerIso,
    MulAut.conj_apply, MulEquiv.coe_toMonoidHom] using hpts

/-- The evaluated cocharacter translates the reduced target chart by the same lattice step. -/
theorem IsChartTorusMap.smul_reduced_chart_step (ht : IsChartTorusMap B B' f g h φ)
    (ν : cocharacterLattice B.S) (t : kˣ) (hu : -IntegerValuation.order v t = 1)
    (w : V B.S) (a : B'.Apartment) :
    rationalPoints.map f (g * (B.cocharacterNormalizer ν t : rationalPoints G) * g⁻¹) •
        (h • B'.apartmentMap ((rootAnnihilator B'.i).mkQ (cocharacterMapReal φ w) +ᵥ a)) =
      h • B'.apartmentMap
        ((rootAnnihilator B'.i).mkQ (cocharacterMapReal φ (w + 1 ⊗ₜ[ℤ] ν)) +ᵥ a) := by
  have hstep := B'.cocharacterNormalizer_smul_translate (ν ≫ φ) t hu
    (cocharacterMapReal φ w) (a, 0)
  rw [← cocharacterMapReal_tmul, ← map_add] at hstep
  have hr := congrArg Prod.fst hstep
  change B'.cocharacterNormalizer (ν ≫ φ) t •
      ((rootAnnihilator B'.i).mkQ (cocharacterMapReal φ w) +ᵥ a) =
    (rootAnnihilator B'.i).mkQ (cocharacterMapReal φ (w + 1 ⊗ₜ[ℤ] ν)) +ᵥ a at hr
  rw [ht.map_cocharacterNormalizer, mul_smul, mul_smul, inv_smul_smul,
    B'.normalizer_smul_apartmentMap, hr]

/-- Matching a pair of enlarged charts also matches the restriction of rational characters. -/
theorem IsChartTorusMap.characterRestriction (ht : IsChartTorusMap B B' f g h φ)
    (χ : rationalCharacters H) :
    φ ≫ Cartan.characterRestriction B'.i χ =
      Cartan.characterRestriction B.i (characterRestrict f χ) := by
  change B.i ≫ (G.innerIso g).hom ≫ f =
    CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom at ht
  have hχ := congrArg (fun q => q ≫ χ.toMul) ht
  have he := (characterRestrict f χ).comp_innerIso_hom g
  change (G.innerIso g).hom ≫ (f ≫ χ.toMul) = f ≫ χ.toMul at he
  simp only [Category.assoc, χ.comp_innerIso_hom h, he] at hχ
  exact congrArg Additive.ofMul hχ.symm

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
/-- The pullback of a target character evaluates on a conjugate by evaluating it before conjugation. -/
theorem rationalCharacterEval_map_conj (χ : rationalCharacters H) (f : G ⟶ H)
    (g p : rationalPoints G) :
    rationalCharacterEval χ (rationalPoints.map f (g * p * g⁻¹)) =
      rationalCharacterEval (characterRestrict f χ) p := by
  rw [← rationalCharacterEval_characterRestrict]
  let c := rationalCharacterEvalHom (characterRestrict f χ)
  change c.toMul (g * p * g⁻¹) = c.toMul p
  rw [map_mul, map_mul, map_inv, mul_comm (c.toMul g), mul_inv_cancel_right]

/-- Equivariance on the reduced points and on the source enlarged apartment gives
equivariance on the target enlarged points by restricting rational characters. -/
theorem IsChartTorusMap.smul_chart_eq_of_fst (ht : IsChartTorusMap B B' f g h φ)
    (n : normalizerPoints B.i) (w w' : V B.S)
    (x₀ : B.EnlargedApartment) (y₀ : B'.EnlargedApartment)
    (hn : n • (B.enlargedTranslation w +ᵥ x₀) = B.enlargedTranslation w' +ᵥ x₀)
    (hr : (rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) •
        B'.enlargedChartTranslate h φ y₀ w).1 = (B'.enlargedChartTranslate h φ y₀ w').1) :
    rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) •
        B'.enlargedChartTranslate h φ y₀ w = B'.enlargedChartTranslate h φ y₀ w' := by
  refine Prod.ext hr ?_
  apply (EnlargedCentral.equiv v H).injective
  apply AddMonoidHom.ext
  intro χ
  let ψ := characterRestrict f χ
  have hn := congrArg (fun x : B.EnlargedApartment => EnlargedCentral.equiv v G x.2 ψ) hn
  change EnlargedCentral.equiv v G
      ((n : rationalPoints G) • ((B.enlargedTranslation w).2 + x₀.2)) ψ =
    EnlargedCentral.equiv v G ((B.enlargedTranslation w').2 + x₀.2) ψ at hn
  change EnlargedCentral.equiv v H
      (rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) •
        (h • ((B'.enlargedTranslation (cocharacterMapReal φ w)).2 + y₀.2))) χ =
    EnlargedCentral.equiv v H
      (h • ((B'.enlargedTranslation (cocharacterMapReal φ w')).2 + y₀.2)) χ
  simp only [EnlargedCentral.smul_apply, map_add, AddMonoidHom.add_apply,
    enlargedTranslation_snd_apply] at hn ⊢
  rw [eval_cocharacterMapReal, eval_cocharacterMapReal, ht.characterRestriction,
    rationalCharacterEval_map_conj]
  change eval B.S (Cartan.characterRestriction B.i ψ) w + _ - _ - _ =
    eval B.S (Cartan.characterRestriction B.i ψ) w' + _ - _
  linarith

end Langlands.Geometry.Building.IntegerValuationBuildingData
