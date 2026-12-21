import Langlands.Endoscopy.Weighted.ParahoricRadical
import Langlands.Endoscopy.Weighted.RadicalOpposition
import Langlands.Endoscopy.Weighted.LeviDescentActualProof

/-! # Change of variables in the radical of a smooth model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8000

namespace ParahoricRadical
open LeviLatticeActual LeviDescentActual

private theorem det_conj {k V : Type*} [Field k] [LieRing V] [LieAlgebra k V]
    (n : Submodule k V) (Z : V) (E : V ≃ₗ⁅k⁆ V) (he : n.map E.toLinearEquiv.toLinearMap = n)
    (hn : ∀ x ∈ n, LieAlgebra.ad k V Z x ∈ n)
    (Z' : V) (hZ' : E Z = Z') (hn' : ∀ x ∈ n, LieAlgebra.ad k V Z' x ∈ n) :
    LinearMap.det ((LieAlgebra.ad k V Z').restrict hn') =
      LinearMap.det ((LieAlgebra.ad k V Z).restrict hn) := by
  subst Z'
  let e := (E.toLinearEquiv.submoduleMap n).trans (LinearEquiv.ofEq _ _ he)
  have h : (LieAlgebra.ad k V (E Z)).restrict hn' =
      e.toLinearMap ∘ₗ (LieAlgebra.ad k V Z).restrict hn ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (E.map_lie Z x).symm
  rw [h, LinearMap.det_conj]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  (M : IntegralModel ↥𝒪[F] F G) (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
  [IsAffineHom (M.cellLevi χ).X.hom]
  [IsAffineHom (Dynamic.Affine.unipotentScheme (M.genericCocharacter χ)).X.hom]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom (M.cellLevi χ).X.hom] in
private theorem map_unipotent [LocallyOfFiniteType G.X.hom] (m : rationalPoints (M.cellLevi χ)) :
    (unipotentLie M χ).map
      (RationalLie.conjugation G (rationalPoints.map (M.cellLeviHom χ) m)).toLinearEquiv.toLinearMap =
        unipotentLie M χ := by
  let g := rationalPoints.map (M.cellLeviHom χ) m
  let ν := M.genericCocharacter χ
  have hmem : g ∈ (torusCentralizer ν).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [torusCentralizer_gm_eq_dynamicCentralizer, ← (M.isRepresentedBy_cellLeviHom χ).2]
    exact SubgroupFunctor.mem_range.mpr ⟨m, rfl⟩
  have hnorm : IsNormalizingPoint ν g (Iso.refl _) :=
    isNormalizingPoint_refl_iff.mpr ((mem_torusCentralizer_base_iff ν g).mp hmem)
  have hcoeff : AffineWeil.sectionsCoeffEquiv F G g = G.constantPoint g _ := by
    change (ringTestSelfIso F).hom ≫ g = _
    unfold constantPoint
    congr 1
    apply Over.OverMorphism.ext
    change 𝟙 _ = Spec.map (𝟙 (CommRingCat.of F))
    simp
  have he : (RationalLie.conjugation G g).toLinearEquiv.toLinearMap = basePointAdjoint g := by
    change adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) = _
    rw [hcoeff]
  rw [he, unipotentLie, range_unipotentHom, positiveWeights, Submodule.map_iSup]
  refine iSup_congr fun n => ?_
  simpa only [Iso.refl_inv, Category.id_comp] using
    hnorm.map_weightSpace (Gm.powerHom (Spec (CommRingCat.of F)) ((n : ℤ) + 1))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem bracket (hG : IsConnectedReductive G) (z : RationalLie.Space (M.cellLevi χ)) :
    (∀ x ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ z) x ∈ unipotentLie M χ) ∧
    (∀ x ∈ negativeWeights (M.genericCocharacter χ), LieAlgebra.ad F _ (leviLie M χ z) x ∈
      negativeWeights (M.genericCocharacter χ)) := by
  have : IsAffineHom (Dynamic.Affine.centralizerScheme (M.genericCocharacter χ)).X.hom :=
    ‹IsAffineHom (M.cellLevi χ).X.hom›
  have : IsAffineHom (Dynamic.Affine.unipotentScheme
      (M.genericCocharacter (Dynamic.oppositeCocharacter χ))).X.hom := unipotentScheme_isAffineHom _
  have : Smooth G.X.hom := hG.smooth
  rw [← range_unipotentHom_opposite]
  exact leviBracket hG _ _ (M.genericCocharacter_opposite χ) z

private theorem base_factor (hG : IsConnectedReductive G) (z : RationalLie.Space (M.cellLevi χ))
    (ht : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧ (Lie.elementCentralizer G (leviLie M χ z).toMul).IsRepresentedBy j) :
    ∀ hn : ∀ x ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ z) x ∈ unipotentLie M χ,
      LinearMap.det ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hn) ≠ 0 ∧
        ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F
            (LinearMap.det ((LieAlgebra.ad F _ (leviLie M χ z)).restrict hn)))⁻¹ =
          ENNReal.ofReal (lieDiscriminantFactor F z / lieDiscriminantFactor F (leviLie M χ z)) := by
  have : Smooth G.X.hom := hG.smooth
  rw [unipotentLie, range_unipotentHom]
  intro hn
  obtain ⟨T, j, hj, hr⟩ := ht
  let ν := M.genericCocharacter χ
  have he : Function.Injective (leviLie M χ) := by
    have : Mono (M.cellLeviHom χ).hom.hom := (M.isRepresentedBy_cellLeviHom χ).1
    exact Lie.targetMapLinear_injective (M.cellLeviHom χ) F
  have heq : LinearMap.range (leviLie M χ).toLinearMap = weightSpace ν 0 := by
    rw [leviLie, range_cellLeviHom, Gm.powerHom_apply, zero_smul]
  have hz : leviLie M χ z ∈ weightSpace ν 0 := by
    rw [← heq]
    exact LinearMap.mem_range_self _ z
  have hm := (bracket M χ hG z).2
  obtain ⟨hker, hd, hdual⟩ := RadicalOpposition.centralizer_det ν j hG hj _ hz hr hn hm
  have hc : IsCompl (LinearMap.range (leviLie M χ).toLinearMap)
      (positiveWeights ν ⊔ negativeWeights ν) := by
    rw [leviLie, range_cellLeviHom]
    exact isCompl_zero_sup ν
  rw [← heq] at hker
  have hf := RadicalOpposition.factor (leviLie M χ) _ _ he hc (disjoint_positive_negative ν)
    z hker hn hm hdual
  rw [hf.1] at hd
  have hz' := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).1
  have hpos : 0 < lieDiscriminantFactor F z := Real.sqrt_pos.mpr (AbsoluteValue.pos _ hz')
  refine ⟨fun h0 => (mul_ne_zero_iff.mp hd).2 ?_, ofReal_inv_eq_ratio hpos.ne' hf.2⟩
  rw [h0, sq, zero_mul]

private theorem conjugate_factor (hG : IsConnectedReductive G) (z : RationalLie.Space (M.cellLevi χ))
    (ht : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧ (Lie.elementCentralizer G (leviLie M χ z).toMul).IsRepresentedBy j)
    (m : rationalPoints (M.cellLevi χ))
    (hu : ∀ x ∈ unipotentLie M χ, LieAlgebra.ad F _ (leviLie M χ (m • z)) x ∈ unipotentLie M χ) :
    LinearMap.det ((LieAlgebra.ad F _ (leviLie M χ (m • z))).restrict hu) ≠ 0 ∧
      ENNReal.ofReal (LocalField.residueNormalizedAbsoluteValue F
          (LinearMap.det ((LieAlgebra.ad F _ (leviLie M χ (m • z))).restrict hu)))⁻¹ =
        ENNReal.ofReal (lieDiscriminantFactor F z / lieDiscriminantFactor F (leviLie M χ z)) := by
  have : Smooth G.X.hom := hG.smooth
  have hn := (bracket M χ hG z).1
  have he := det_conj (unipotentLie M χ) (leviLie M χ z)
    (RationalLie.conjugation G (rationalPoints.map (M.cellLeviHom χ) m))
    (map_unipotent M χ m) hn (leviLie M χ (m • z)) (smul_targetMapLieHom _ m z) hu
  rw [he]
  exact base_factor M χ hG z ht hn

open UnipotentPushforward

/-- A continuous triangular map with invertible linear part in positive
weight coordinates is a continuous bijection onto the given submodule. -/
private theorem chart_bijective {U V : Type u} [TopologicalSpace U]
    [AddCommGroup V] [Module F V] [TopologicalSpace V] (L : Submodule F V)
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (E : (Fin n → F) ≃ₜ U)
    (ℓ : (Fin n → F) ≃L[F] L) (A : Module.End F L) (hdet : LinearMap.det A ≠ 0)
    (N : U → V) (hm : ∀ t, N t ∈ L) (hc : Continuous fun v => ℓ.symm ⟨_, hm (E v)⟩)
    (htri : ∀ y w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i + 1 →
      ℓ.symm ⟨_, hm (E (y + w))⟩ k = ℓ.symm ⟨_, hm (E y)⟩ k + ℓ.symm (A (ℓ w)) k)
    (hA : ∀ w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i →
      ℓ.symm (A (ℓ w)) k = 0) :
    Continuous N ∧ Set.BijOn N Set.univ (L : Set V) := by
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let : MeasurableSpace (Fin n → F) := borel _
  have : BorelSpace (Fin n → F) := ⟨rfl⟩
  let Φ := fun v => ℓ.symm ⟨_, hm (E v)⟩
  let B := ℓ.symm.toLinearEquiv.toLinearMap ∘ₗ A ∘ₗ ℓ.symm.toLinearEquiv.symm.toLinearMap
  have hinj : Function.Injective B := by
    have hb : LinearMap.det B = LinearMap.det A := LinearMap.det_conj A _
    exact ((Module.End.isUnit_iff B).mp ((LinearMap.isUnit_iff_isUnit_det B).mpr
      (isUnit_iff_ne_zero.mpr (hb.symm ▸ hdet)))).1
  have hbij : Function.Bijective Φ := by
    refine (unipotentBijection Measure.addHaar (coordFiltration F d) (Finset.univ.sup d)
      ?_ ?_ ?_ B ?_ hinj Φ hc.measurable ?_).1
    · ext v
      simp only [Submodule.mem_top, iff_true, mem_coordFiltration]
      intro j hj
      exact absurd hj (Nat.not_le.2 (hd j))
    · ext v
      simp only [Submodule.mem_bot, mem_coordFiltration]
      refine ⟨fun hv => funext fun j => hv j (Finset.le_sup (Finset.mem_univ j)), ?_⟩
      rintro rfl j _
      rfl
    · intro i i' hii' v hv j hj
      exact hv j (hj.trans hii')
    · exact fun i w hw => hA w i hw
    · intro i y w hw k hk
      change ℓ.symm ⟨_, hm (E (y + w))⟩ k - ℓ.symm ⟨_, hm (E y)⟩ k - ℓ.symm (A (ℓ w)) k = 0
      rw [htri y w i hw k hk]
      ring
  let f : U → L := fun t => ⟨_, hm t⟩
  have he : f = ℓ ∘ Φ ∘ E.symm := by
    funext t
    simp [f, Φ]
  have hfc : Continuous f := by
    rw [he]
    exact ℓ.continuous.comp (hc.comp E.symm.continuous)
  have hfb : Function.Bijective f := by
    rw [he]
    exact ℓ.bijective.comp (hbij.comp E.symm.bijective)
  refine ⟨continuous_subtype_val.comp hfc, fun t _ => hm t, ?_, ?_⟩
  · exact fun _ _ _ _ h => hfb.1 (Subtype.ext h)
  · intro x hx
    obtain ⟨t, ht⟩ := hfb.2 ⟨x, hx⟩
    exact ⟨t, Set.mem_univ _, congrArg Subtype.val ht⟩

end ParahoricRadical

attribute [local instance] unipotentPointTop unipotentPointMeasurable lieSpaceTop lieSpaceMeasurable
open ParahoricRadical UnipotentPushforward
open GroupScheme.Corepresented.UnipotentPrimitive GroupScheme.IntegralModel.DynamicUnipotent

/-- The inverse-adjoint displacement identifies the radical with its Lie algebra
and scales normalized Haar measure by the discriminant ratio. -/
theorem parahoricRadical : ParahoricRadicalStatement.{u} := by
  intro F _ _ _ _ G _ _ hG M _ χ _ _ z ht du _ hdu dN _ hdN l
  have : Smooth G.X.hom := hG.smooth
  let z' := l⁻¹ • z
  have hu := (bracket M χ hG z').1
  obtain ⟨hdet, hratio⟩ := conjugate_factor M χ hG z ht l⁻¹ hu
  obtain ⟨n, d, y, hd, hhom, hy⟩ := exists_coordinates M χ
  let E := subgroupCoordinates M χ hy
  let ℓ := lieCoordinates M χ hy
  have hm := smul_sub_mem_unipotentLie M χ hy hd hhom z'
  have hc : Continuous fun v => ℓ.symm ⟨_, hm (E v)⟩ := by
    simp only [ℓ, E, lieCoordinates_symm_smul_sub M χ hy hd hhom z']
    exact continuous_commVector M χ hy z'
  have htri : ∀ v w (i : ℕ), (∀ j, d j ≤ i → w j = 0) → ∀ k, d k ≤ i + 1 →
      ℓ.symm ⟨_, hm (E (v + w))⟩ k = ℓ.symm ⟨_, hm (E v)⟩ k +
        ℓ.symm ((LieAlgebra.ad F _ (leviLie M χ z')).restrict hu (ℓ w)) k := by
    intro v w i hw k hk
    simp only [ℓ, E, lieCoordinates_symm_smul_sub M χ hy hd hhom z']
    exact commVector_subgroupCoordinates_add M χ hy hd hhom z' hu v w i hw k hk
  have ha := lieCoordinates_symm_ad_eq_zero M χ hy hd hhom z' hu
  have hbij := chart_bijective (unipotentLie M χ) d hd E ℓ _ hdet _ hm hc htri ha
  refine ⟨hbij.1, hbij.2, ?_⟩
  intro φ hφ
  refine (lintegral_unipotentPushforward_of_coordinates unipotentBijection M χ du hdu dN hdN
    z' hu hdet φ hφ d hd E ?_ ℓ hm hc htri ha
    (subgroupCoordinates_preimage_eq_lieCoordinates_preimage M χ hy)).trans ?_
  · intro g v w i hw k hk
    exact symm_mul_apply_add_of_mulEquiv hy d hhom hd (subgroupMulEquiv M χ)
      E.toEquiv (fun h j => subgroupCoordinates_symm_apply M χ hy h j) g v w i hw k hk
  · exact congrArg (· * ∫⁻ N, φ N ∂dN) hratio

end Langlands.Endoscopy.Weighted
