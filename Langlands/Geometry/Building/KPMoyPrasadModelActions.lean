import Langlands.Geometry.Building.KPMoyPrasadModelComparison
import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.GroupScheme.IntegralModel.CocharacterConjugationAction
import Langlands.GroupScheme.IntegralModel.UnramifiedSchemeMorphismExtension

/-! # Conjugation and commutators on the integral Moy–Prasad models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal ValuativeRel commutatorElement

namespace Langlands.Geometry.Building.ParahoricBuildingData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment)

local notation "𝒢" => P.moyPrasadModel hG hP h x

private instance : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

private def genericCommutator (G : GroupScheme (Spec (CommRingCat.of F))) :
    (G ⊗ G).X ⟶ G.X :=
  ⁅(fst G G).hom.hom, (snd G G).hom.hom⁆

omit [IsAffineHom G.X.hom] in
private theorem genericCommutator_baseChange
    (g : rationalPoints (baseChanged F (inertiaFixedField F) (G ⊗ G))) :
    (g ≫ (Over.pullback (baseMap F (inertiaFixedField F))).map (genericCommutator G) :
      rationalPoints (baseChanged F (inertiaFixedField F) G)) =
    ⁅rationalPoints.map ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map
        (fst G G)) g,
      rationalPoints.map ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map
        (snd G G)) g⁆ := by
  let b := baseMap F (inertiaFixedField F)
  let T := Over.mk (𝟙 (Spec (CommRingCat.of (inertiaFixedField F))))
  apply (GroupScheme.baseChangePointsEquiv b G T).injective
  change ((Over.mapPullbackAdj b).homEquiv T G.X).symm
    (g ≫ (Over.pullback b).map (genericCommutator G)) = _
  rw [ParabolicQuotient.baseChangePointsEquiv_comp_map]
  simp only [genericCommutator, commutatorElement_def, MonObj.comp_mul, GrpObj.comp_inv,
    map_mul, map_inv, rationalPoints.map_apply]
  rw [← GroupScheme.baseChangePointsEquiv_comp b (fst G G) T g,
    ← GroupScheme.baseChangePointsEquiv_comp b (snd G G) T g]

private theorem exists_moyPrasadModelCommutator (t r : ℝ≥0) :
    ∃ c : (𝒢 t).group.X ⊗ (𝒢 r).group.X ⟶ (𝒢 (t + r)).group.X,
      ∀ (T : Over (Spec (CommRingCat.of F))) (g k : T ⟶ G.X),
        lift ((𝒢 t).genericPointsEquiv T g) ((𝒢 r).genericPointsEquiv T k) ≫ c =
          (𝒢 (t + r)).genericPointsEquiv T ⁅g, k⁆ := by
  have hSmooth : ((𝒢 t).product (𝒢 r)).IsSmooth :=
    IntegralModel.product_isSmooth _ _ (P.moyPrasadModel_isSmooth hG hP h x t)
      (P.moyPrasadModel_isSmooth hG hP h x r)
  obtain ⟨c, hc⟩ := IntegralModel.exists_schemeHom_of_unramifiedIntegralPoints
    ((𝒢 t).product (𝒢 r)) (𝒢 (t + r)) hSmooth (genericCommutator G) (by
      intro g hg
      let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
        Valuation.HasExtension.instAlgebraInteger
          (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
      let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
        Valuation.HasExtension.instIsScalarTowerInteger
          (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
      have h₁ := (((𝒢 t).productFst (𝒢 r)).baseChangeCoefficients
        (fixedFieldIntegers F) (inertiaFixedField F)).map_mem_integralPoints hg
      have h₂ := (((𝒢 t).productSnd (𝒢 r)).baseChangeCoefficients
        (fixedFieldIntegers F) (inertiaFixedField F)).map_mem_integralPoints hg
      change _ ∈ (𝒢 t).baseChangeUnramified.integralPoints at h₁
      change _ ∈ (𝒢 r).baseChangeUnramified.integralPoints at h₂
      rw [P.moyPrasadModel_unramifiedIntegralPoints hG hP h x t] at h₁
      rw [P.moyPrasadModel_unramifiedIntegralPoints hG hP h x r] at h₂
      rw [genericCommutator_baseChange,
        P.moyPrasadModel_unramifiedIntegralPoints hG hP h x (t + r)]
      let L := P.unramifiedApartmentLift.2
      apply L.buildingData.minimalCongruentMoyPrasad_commutator_le L.centralizer_isTorus
        (L.e x) t r
      exact Subgroup.commutator_mem_commutator h₁ h₂)
  refine ⟨c, fun T g k => ?_⟩
  rw [← IntegralModel.genericPointsEquiv_product_lift,
    IntegralModel.genericPointsEquiv_comp_schemeHom _ _ hc]
  simp only [genericCommutator, commutatorElement_def, MonObj.comp_mul, GrpObj.comp_inv]
  change (𝒢 (t + r)).genericPointsEquiv T
      (((lift g k ≫ fst G.X G.X) * (lift g k ≫ snd G.X G.X)) *
        (lift g k ≫ fst G.X G.X)⁻¹ * (lift g k ≫ snd G.X G.X)⁻¹) = _
  rw [lift_fst, lift_snd]

/-- The generic commutator extends to a map from the product of the models at depths
`t` and `r` into the model at depth `t + r`. -/
def moyPrasadModelCommutator (t r : ℝ≥0) :
    (𝒢 t).group.X ⊗ (𝒢 r).group.X ⟶ (𝒢 (t + r)).group.X :=
  (exists_moyPrasadModelCommutator P hG hP h x t r).choose

theorem moyPrasadModelCommutator_genericPoints (t r : ℝ≥0)
    (T : Over (Spec (CommRingCat.of F))) (g k : T ⟶ G.X) :
    lift ((𝒢 t).genericPointsEquiv T g) ((𝒢 r).genericPointsEquiv T k) ≫
        P.moyPrasadModelCommutator hG hP h x t r =
      (𝒢 (t + r)).genericPointsEquiv T ⁅g, k⁆ :=
  (exists_moyPrasadModelCommutator P hG hP h x t r).choose_spec T g k

theorem moyPrasadModelHom_genericPoints {r s : ℝ≥0} (hrs : r ≤ s)
    {T : Over (Spec (CommRingCat.of F))} (g : T ⟶ G.X) :
    (𝒢 s).genericPointsEquiv T g ≫ (P.moyPrasadModelHom hG hP h x hrs).hom.hom.hom =
      (𝒢 r).genericPointsEquiv T g := by
  rw [IntegralModel.genericPointsEquiv_comp_hom, Grp.id_hom_hom, Category.comp_id]

private def genericConjugation (G : GroupScheme (Spec (CommRingCat.of F))) :
    (G ⊗ G).X ⟶ G.X :=
  (fst G G).hom.hom * (snd G G).hom.hom * ((fst G G).hom.hom)⁻¹

omit [IsAffineHom G.X.hom] in
private theorem genericConjugation_baseChange
    (g : rationalPoints (baseChanged F (inertiaFixedField F) (G ⊗ G))) :
    (g ≫ (Over.pullback (baseMap F (inertiaFixedField F))).map (genericConjugation G) :
      rationalPoints (baseChanged F (inertiaFixedField F) G)) =
    let a := rationalPoints.map ((GroupScheme.baseChange (baseMap F
      (inertiaFixedField F))).map (fst G G)) g
    let b := rationalPoints.map ((GroupScheme.baseChange (baseMap F
      (inertiaFixedField F))).map (snd G G)) g
    a * b * a⁻¹ := by
  let b := baseMap F (inertiaFixedField F)
  let T := Over.mk (𝟙 (Spec (CommRingCat.of (inertiaFixedField F))))
  apply (GroupScheme.baseChangePointsEquiv b G T).injective
  change ((Over.mapPullbackAdj b).homEquiv T G.X).symm
    (g ≫ (Over.pullback b).map (genericConjugation G)) = _
  rw [ParabolicQuotient.baseChangePointsEquiv_comp_map]
  simp only [genericConjugation, MonObj.comp_mul, GrpObj.comp_inv,
    map_mul, map_inv, rationalPoints.map_apply]
  rw [← GroupScheme.baseChangePointsEquiv_comp b (fst G G) T g,
    ← GroupScheme.baseChangePointsEquiv_comp b (snd G G) T g]

private theorem exists_modelConjugation (r : ℝ≥0) :
    ∃ c : (𝒢 0).group.X ⊗ (𝒢 r).group.X ⟶ (𝒢 r).group.X,
      ∀ (T : Over (Spec (CommRingCat.of F))) (g k : T ⟶ G.X),
        lift ((𝒢 0).genericPointsEquiv T g) ((𝒢 r).genericPointsEquiv T k) ≫ c =
          (𝒢 r).genericPointsEquiv T (g * k * g⁻¹) := by
  have hSmooth : ((𝒢 0).product (𝒢 r)).IsSmooth :=
    IntegralModel.product_isSmooth _ _ (P.moyPrasadModel_isSmooth hG hP h x 0)
      (P.moyPrasadModel_isSmooth hG hP h x r)
  obtain ⟨c, hc⟩ := IntegralModel.exists_schemeHom_of_unramifiedIntegralPoints
    ((𝒢 0).product (𝒢 r)) (𝒢 r) hSmooth (genericConjugation G) (by
      intro g hg
      let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
        Valuation.HasExtension.instAlgebraInteger
          (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
      let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
        Valuation.HasExtension.instIsScalarTowerInteger
          (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
      have h₁ := (((𝒢 0).productFst (𝒢 r)).baseChangeCoefficients
        (fixedFieldIntegers F) (inertiaFixedField F)).map_mem_integralPoints hg
      have h₂ := (((𝒢 0).productSnd (𝒢 r)).baseChangeCoefficients
        (fixedFieldIntegers F) (inertiaFixedField F)).map_mem_integralPoints hg
      change _ ∈ (𝒢 0).baseChangeUnramified.integralPoints at h₁
      change _ ∈ (𝒢 r).baseChangeUnramified.integralPoints at h₂
      rw [P.moyPrasadModel_unramifiedIntegralPoints hG hP h x 0] at h₁
      rw [P.moyPrasadModel_unramifiedIntegralPoints hG hP h x r] at h₂
      rw [genericConjugation_baseChange, P.moyPrasadModel_unramifiedIntegralPoints hG hP h x r]
      let L := P.unramifiedApartmentLift.2
      exact (Subgroup.mem_normalizer_iff.mp
        (L.buildingData.minimalCongruentMoyPrasad_normality L.centralizer_isTorus (L.e x) r
          h₁) _).mp h₂)
  refine ⟨c, fun T g k => ?_⟩
  rw [← IntegralModel.genericPointsEquiv_product_lift,
    IntegralModel.genericPointsEquiv_comp_schemeHom _ _ hc]
  simp only [genericConjugation, MonObj.comp_mul, GrpObj.comp_inv]
  change (𝒢 r).genericPointsEquiv T
      ((lift g k ≫ fst G.X G.X) * (lift g k ≫ snd G.X G.X) *
        (lift g k ≫ fst G.X G.X)⁻¹) = _
  rw [lift_fst, lift_snd]

private def actionOfGenericConjugation
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (M N : IntegralModel R K H)
    (c : M.group.X ⊗ N.group.X ⟶ N.group.X)
    (hc : ∀ (T : Over (Spec (CommRingCat.of K))) (g k : T ⟶ H.X),
      lift (M.genericPointsEquiv T g) (N.genericPointsEquiv T k) ≫ c =
        N.genericPointsEquiv T (g * k * g⁻¹)) :
    AutomorphicAction M.group N.group := by
  let E := N.genericPointsEquiv
  let E₀ := M.genericPointsEquiv
  let U := M.group.X
  let V := N.group.X
  have : Flat (U ⊗ (U ⊗ V)).hom :=
    prop_tensor_hom (@Flat) U (U ⊗ V) M.flat (prop_tensor_hom (@Flat) U V M.flat N.flat)
  have : Flat (U ⊗ (V ⊗ V)).hom :=
    prop_tensor_hom (@Flat) U (V ⊗ V) M.flat (prop_tensor_hom (@Flat) V V N.flat N.flat)
  have hOne : lift (1 : V ⟶ U) (𝟙 V) ≫ c = 𝟙 V := by
    apply IntegralModel.hom_ext_of_genericPoints (K := K)
    intro T z
    obtain ⟨k, rfl⟩ := (E T).surjective z
    rw [comp_lift_assoc, MonObj.comp_one, Category.comp_id,
      ← (E₀ T).map_one, hc, one_mul, inv_one, mul_one]
  have hMulLeft :
      lift (fst U (U ⊗ V) * (snd _ _ ≫ fst U V)) (snd _ _ ≫ snd U V) ≫ c =
        lift (fst U (U ⊗ V)) (lift (snd _ _ ≫ fst U V) (snd _ _ ≫ snd U V) ≫ c) ≫
          c := by
    apply IntegralModel.hom_ext_of_genericPoints (K := K)
    intro T z
    obtain ⟨g, hg⟩ := (E₀ T).surjective (z ≫ fst U (U ⊗ V))
    obtain ⟨g', hg'⟩ := (E₀ T).surjective (z ≫ snd _ _ ≫ fst U V)
    obtain ⟨k, hk⟩ := (E T).surjective (z ≫ snd _ _ ≫ snd U V)
    rw [comp_lift_assoc, MonObj.comp_mul, ← hg, ← hg', ← hk, ← map_mul, hc,
      comp_lift_assoc, comp_lift_assoc, ← hg, ← hg', ← hk, hc, hc]
    exact congrArg (E T) (by
      simpa only [AutomorphicAction.conjugation_act, Grp.id_hom_hom, Category.comp_id] using
        (AutomorphicAction.conjugation (𝟙 H)).act_mul_left g g' k)
  have hMulRight :
      lift (fst U (V ⊗ V)) ((snd _ _ ≫ fst V V) * (snd _ _ ≫ snd V V)) ≫ c =
        (lift (fst U (V ⊗ V)) (snd _ _ ≫ fst V V) ≫ c) *
          (lift (fst U (V ⊗ V)) (snd _ _ ≫ snd V V) ≫ c) := by
    apply IntegralModel.hom_ext_of_genericPoints (K := K)
    intro T z
    obtain ⟨g, hg⟩ := (E₀ T).surjective (z ≫ fst U (V ⊗ V))
    obtain ⟨k, hk⟩ := (E T).surjective (z ≫ snd _ _ ≫ fst V V)
    obtain ⟨k', hk'⟩ := (E T).surjective (z ≫ snd _ _ ≫ snd V V)
    rw [comp_lift_assoc, MonObj.comp_mul, ← hg, ← hk, ← hk', ← map_mul, hc,
      MonObj.comp_mul, comp_lift_assoc, comp_lift_assoc, ← hg, ← hk, ← hk', hc, hc, ← map_mul]
    exact congrArg (E T) (by
      simpa only [AutomorphicAction.conjugation_act, Grp.id_hom_hom, Category.comp_id] using
        (AutomorphicAction.conjugation (𝟙 H)).act_mul_right g k k')
  refine ⟨c, ?_, ?_, ?_⟩
  · intro T k
    simpa only [U, V, comp_lift_assoc, MonObj.comp_one, Category.comp_id] using
      congrArg (fun f => k ≫ f) hOne
  · intro T g g' k
    simpa only [U, V, comp_lift_assoc, comp_lift, MonObj.comp_mul, lift_fst, lift_snd_assoc,
      lift_fst_assoc, lift_snd] using congrArg (fun f => lift g (lift g' k) ≫ f) hMulLeft
  · intro T g k k'
    simpa only [U, V, comp_lift_assoc, MonObj.comp_mul, lift_fst, lift_snd_assoc, lift_fst_assoc,
      lift_snd] using congrArg (fun f => lift g (lift k k') ≫ f) hMulRight

/-- The depth-zero model acts by group automorphisms on the model at each nonnegative depth,
extending ordinary conjugation on the generic fibre. -/
def moyPrasadModelAction (r : ℝ≥0) : AutomorphicAction (𝒢 0).group (𝒢 r).group :=
  let hex := exists_modelConjugation P hG hP h x r
  actionOfGenericConjugation (𝒢 0) (𝒢 r) hex.choose hex.choose_spec

theorem moyPrasadModelAction_genericPoints (r : ℝ≥0)
    (T : Over (Spec (CommRingCat.of F))) (g k : T ⟶ G.X) :
    (P.moyPrasadModelAction hG hP h x r).act
        ((𝒢 0).genericPointsEquiv T g) ((𝒢 r).genericPointsEquiv T k) =
      (𝒢 r).genericPointsEquiv T (g * k * g⁻¹) :=
  (exists_modelConjugation P hG hP h x r).choose_spec T g k

private theorem product_hom_ext
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (M N : IntegralModel R K H)
    {Z : Over (Spec (CommRingCat.of R))} [IsSeparated Z.hom]
    {α β : M.group.X ⊗ N.group.X ⟶ Z}
    (h : ∀ (T : Over (Spec (CommRingCat.of K))) (g k : T ⟶ H.X),
      lift (M.genericPointsEquiv T g) (N.genericPointsEquiv T k) ≫ α =
        lift (M.genericPointsEquiv T g) (N.genericPointsEquiv T k) ≫ β) :
    α = β := by
  have : Flat (M.group.X ⊗ N.group.X).hom :=
    prop_tensor_hom (@Flat) _ _ M.flat N.flat
  apply IntegralModel.hom_ext_of_genericPoints (K := K)
  intro T z
  obtain ⟨g, hg⟩ := (M.genericPointsEquiv T).surjective (z ≫ fst _ _)
  obtain ⟨k, hk⟩ := (N.genericPointsEquiv T).surjective (z ≫ snd _ _)
  have heq := h T g k
  rw [hg, hk, lift_comp_fst_snd] at heq
  exact heq

private theorem actionOfGenericConjugation_naturality
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (M N N' : IntegralModel R K H)
    (i : N.Hom N' (𝟙 H))
    (a : AutomorphicAction M.group N.group) (a' : AutomorphicAction M.group N'.group)
    (ha : ∀ (T : Over (Spec (CommRingCat.of K))) (g k : T ⟶ H.X),
      a.act (M.genericPointsEquiv T g) (N.genericPointsEquiv T k) =
        N.genericPointsEquiv T (g * k * g⁻¹))
    (ha' : ∀ (T : Over (Spec (CommRingCat.of K))) (g k : T ⟶ H.X),
      a'.act (M.genericPointsEquiv T g) (N'.genericPointsEquiv T k) =
        N'.genericPointsEquiv T (g * k * g⁻¹))
    {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ M.group.X) (k : T ⟶ N.group.X) :
    a.act g k ≫ i.hom.hom.hom = a'.act g (k ≫ i.hom.hom.hom) := by
  have hi {T : Over (Spec (CommRingCat.of K))} (k : T ⟶ H.X) :
      N.genericPointsEquiv T k ≫ i.hom.hom.hom = N'.genericPointsEquiv T k := by
    rw [IntegralModel.genericPointsEquiv_comp_hom, Grp.id_hom_hom, Category.comp_id]
  have heq : a.hom ≫ i.hom.hom.hom =
      lift (fst M.group.X N.group.X) (snd M.group.X N.group.X ≫ i.hom.hom.hom) ≫
        a'.hom := by
    apply product_hom_ext M N
    intro T g k
    rw [← Category.assoc, ← AutomorphicAction.act_eq, ha, hi, comp_lift_assoc,
      lift_fst, lift_snd_assoc, hi, ← AutomorphicAction.act_eq, ha']
  have heq' := congrArg (fun f => lift g k ≫ f) heq
  simpa only [comp_lift_assoc, lift_fst, lift_snd_assoc, AutomorphicAction.act,
    Category.assoc] using heq'

/-- The homomorphisms from deeper to shallower integral models intertwine the depth-zero
action on every test scheme. -/
theorem moyPrasadModelAction_naturality {r s : ℝ≥0} (hrs : r ≤ s)
    {T : Over (Spec (CommRingCat.of ↥𝒪[F]))}
    (g : T ⟶ (𝒢 0).group.X) (k : T ⟶ (𝒢 s).group.X) :
    (P.moyPrasadModelAction hG hP h x s).act g k ≫
        (P.moyPrasadModelHom hG hP h x hrs).hom.hom.hom =
      (P.moyPrasadModelAction hG hP h x r).act g
        (k ≫ (P.moyPrasadModelHom hG hP h x hrs).hom.hom.hom) :=
  actionOfGenericConjugation_naturality (𝒢 0) (𝒢 s) (𝒢 r)
    (P.moyPrasadModelHom hG hP h x hrs) _ _
    (P.moyPrasadModelAction_genericPoints hG hP h x s)
    (P.moyPrasadModelAction_genericPoints hG hP h x r) g k

private theorem commutator_comp_modelHom
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (M N U V : IntegralModel R K H)
    (i : M.Hom U (𝟙 H)) (j : V.Hom N (𝟙 H))
    (c : M.group.X ⊗ N.group.X ⟶ V.group.X)
    (a : AutomorphicAction U.group N.group)
    (hc : ∀ (T : Over (Spec (CommRingCat.of K))) (g k : T ⟶ H.X),
      lift (M.genericPointsEquiv T g) (N.genericPointsEquiv T k) ≫ c =
        V.genericPointsEquiv T ⁅g, k⁆)
    (ha : ∀ (T : Over (Spec (CommRingCat.of K))) (g k : T ⟶ H.X),
      a.act (U.genericPointsEquiv T g) (N.genericPointsEquiv T k) =
        N.genericPointsEquiv T (g * k * g⁻¹)) :
    c ≫ j.hom.hom.hom =
      a.act (fst M.group.X N.group.X ≫ i.hom.hom.hom) (snd M.group.X N.group.X) *
        (snd M.group.X N.group.X)⁻¹ := by
  apply product_hom_ext M N
  intro T g k
  rw [← Category.assoc, hc, IntegralModel.genericPointsEquiv_comp_hom,
    Grp.id_hom_hom, Category.comp_id, MonObj.comp_mul, a.naturality,
    lift_fst_assoc, lift_snd, GrpObj.comp_inv, lift_snd,
    IntegralModel.genericPointsEquiv_comp_hom, Grp.id_hom_hom, Category.comp_id,
    ha, ← map_inv, ← map_mul, commutatorElement_def]

/-- After inclusion into the depth-`r` model, the integral commutator is the difference
between the conjugated point and the original point in the group law. -/
theorem moyPrasadModelCommutator_comp (t r : ℝ≥0)
    (ht : 0 ≤ t) (htr : r ≤ t + r) :
    P.moyPrasadModelCommutator hG hP h x t r ≫
        (P.moyPrasadModelHom hG hP h x htr).hom.hom.hom =
      (P.moyPrasadModelAction hG hP h x r).act
        (fst (𝒢 t).group.X (𝒢 r).group.X ≫
          (P.moyPrasadModelHom hG hP h x ht).hom.hom.hom)
        (snd (𝒢 t).group.X (𝒢 r).group.X) * (snd (𝒢 t).group.X (𝒢 r).group.X)⁻¹ :=
  commutator_comp_modelHom (𝒢 t) (𝒢 r) (𝒢 0) (𝒢 (t + r))
    (P.moyPrasadModelHom hG hP h x ht) (P.moyPrasadModelHom hG hP h x htr)
    (P.moyPrasadModelCommutator hG hP h x t r) (P.moyPrasadModelAction hG hP h x r)
    (P.moyPrasadModelCommutator_genericPoints hG hP h x t r)
    (P.moyPrasadModelAction_genericPoints hG hP h x r)

private theorem commutator_one_right
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {H : GroupScheme (Spec (CommRingCat.of K))} (M N V : IntegralModel R K H)
    (c : M.group.X ⊗ N.group.X ⟶ V.group.X)
    (hc : ∀ (T : Over (Spec (CommRingCat.of K))) (g k : T ⟶ H.X),
      lift (M.genericPointsEquiv T g) (N.genericPointsEquiv T k) ≫ c =
        V.genericPointsEquiv T ⁅g, k⁆) :
    lift (𝟙 M.group.X) (1 : M.group.X ⟶ N.group.X) ≫ c = 1 := by
  apply IntegralModel.hom_ext_of_genericPoints (K := K)
  intro T g
  obtain ⟨g, rfl⟩ := (M.genericPointsEquiv T).surjective g
  rw [comp_lift_assoc, Category.comp_id, MonObj.comp_one, MonObj.comp_one,
    ← (N.genericPointsEquiv T).map_one, hc, commutatorElement_one_right, map_one]

/-- The integral commutator sends the identity of the second factor to the identity
even in the model at depth `t + r`. -/
theorem moyPrasadModelCommutator_one_right (t r : ℝ≥0) :
    lift (𝟙 (𝒢 t).group.X) (1 : (𝒢 t).group.X ⟶ (𝒢 r).group.X) ≫
      P.moyPrasadModelCommutator hG hP h x t r = 1 :=
  commutator_one_right (𝒢 t) (𝒢 r) (𝒢 (t + r)) _
    (P.moyPrasadModelCommutator_genericPoints hG hP h x t r)

end Langlands.Geometry.Building.ParahoricBuildingData
