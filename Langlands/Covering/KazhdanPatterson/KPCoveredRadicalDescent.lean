import Langlands.Covering.KazhdanPatterson.KPHeckeOrbitalDescent
import Langlands.Covering.KazhdanPatterson.CoverParabolic
import Langlands.BaseChange.RadicalConjugationPushforward

/-! # The unipotent change of variables for a covered orbital integral -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure GeneralLinear
open BaseChange (leftQuotient_borelSpace leftQuotientMeasurableSpace
  twistedRadicalFibre coe_twistedRadicalFibre_one relativeParabolicDiscriminant
  radicalConjugationPushforward continuous_twistedRadicalFibre residueAbsoluteNNReal)
open QuotientIntegration (leftQuotientMap leftQuotient_isOpenQuotientMap)
open TraceFormula (twistedCentralizer)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap)
open scoped ENNReal NNReal

attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_secondCountableTopology

section Continuity

variable {G A : Type*} [Group G] [CommGroup A] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Continuity of conjugation upstairs descends first through the projection and then
through the quotient by the base centralizer. -/
theorem continuous_coverOrbitFunction
    (σ : CentralTwoCocycle G A) (D : LocalSplitData (projection σ)) (γ : G) (δ : σ.Extension)
    (hδ : ∀ c ∈ twistedCentralizer (MonoidHom.id G) γ, Commute (sectionMap σ c) δ)
    {f : σ.Extension → ℂ} (hf : @Continuous _ _ D.topology _ f) :
    Continuous (coverOrbitFunction σ γ δ hδ f) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hp : IsOpenQuotientMap (projection σ) :=
    ⟨projection_surjective σ, D.continuous_projection, D.isOpenMap_projection⟩
  rw [(leftQuotient_isOpenQuotientMap (twistedCentralizer (MonoidHom.id G) γ)).isQuotientMap.continuous_iff,
    hp.isQuotientMap.continuous_iff]
  change Continuous (fun x : σ.Extension =>
    f ((sectionMap σ (projection σ x))⁻¹ * δ * sectionMap σ (projection σ x)))
  simp only [sectionMap_inv_mul_mul_eq_of_projection]
  exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)

end Continuity

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (B : BlockShape r)

/-- The lift of a standard unipotent radical to the central extension. -/
def kpBlockRadicalLift : B.unipotentSubgroup F →* σ.Extension :=
  (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem projection_kpBlockRadicalLift (u : B.unipotentSubgroup F) :
    projection σ (kpBlockRadicalLift σ hn B u) = u.val :=
  (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property u

theorem continuous_kpBlockRadicalLift (D : LocalSplitData (projection σ)) :
    @Continuous _ _ _ D.topology (kpBlockRadicalLift σ hn B) :=
  continuous_blockUnipotentSplitting n hn D (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) B

/-- The change of variables in a radical conjugation is given by the ordinary radical
commutator map, lifted through the canonical splitting. -/
theorem kpBlockRadicalLift_conjugation (d : B.Levi F) {δ : σ.Extension}
    (hδ : projection σ δ = B.leviEmbedding F d) (u : B.unipotentSubgroup F) :
    (kpBlockRadicalLift σ hn B u)⁻¹ * δ * kpBlockRadicalLift σ hn B u =
      δ * kpBlockRadicalLift σ hn B (twistedRadicalFibre (1 : F ≃ₐ[F] F) B d u) := by
  let T := blockParabolicTriple (F := F) B
  let s := kpBlockRadicalLift σ hn B
  have hm : projection σ δ⁻¹ ∈ T.M := by
    change projection σ δ⁻¹ ∈ B.leviSubgroup F
    rw [map_inv, hδ, ← map_inv]
    exact ⟨d⁻¹, rfl⟩
  let m : T.M.comap (projection σ) := ⟨δ⁻¹, hm⟩
  let y : B.unipotentSubgroup F := T.conjugate ⟨projection σ δ⁻¹, hm⟩ u
  have hy : δ⁻¹ * s u * δ = s y := by
    have h := T.conjugate_radicalLift (projection σ) s (projection_kpBlockRadicalLift σ hn B)
      n (B.unipotentSubgroupPowerEquiv n hn).surjective σ.ker_projection_le_center
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) m u
    change δ⁻¹ * s u * δ⁻¹⁻¹ = s y at h
    simpa only [inv_inv] using h
  have hfibre : twistedRadicalFibre (1 : F ≃ₐ[F] F) B d u = y⁻¹ * u := by
    apply Subtype.ext
    rw [coe_twistedRadicalFibre_one]
    change _ = (projection σ δ⁻¹ * u.val * (projection σ δ⁻¹)⁻¹)⁻¹ * u.val
    simp only [map_inv, hδ, mul_inv_rev, inv_inv, mul_assoc]
  change (s u)⁻¹ * δ * s u = δ * s _
  rw [hfibre, map_mul, map_inv, ← hy]
  group

section Integral

variable (D : LocalSplitData (projection σ))
  [MeasurableSpace (B.unipotentSubgroup F)] [BorelSpace (B.unipotentSubgroup F)]
  [MeasurableSpace D.base] [BorelSpace D.base]
  (μU : Measure (B.unipotentSubgroup F)) (μK : Measure D.base)

/-- Pushforward of the product radical and compact measures by the quotient
coordinate `(u, k) ↦ [u k]`. -/
def kpRadicalCompactQuotientMeasure (γ : GeneralLinear r F) :
    Measure (QuotientIntegration.LeftQuotient
      (twistedCentralizer (MonoidHom.id (GeneralLinear r F)) γ)) :=
  (μU.prod μK).map (fun p : B.unipotentSubgroup F × D.base =>
    leftQuotientMap (twistedCentralizer (MonoidHom.id (GeneralLinear r F)) γ) (p.1.val * p.2.val))

set_option maxHeartbeats 800000 in
/-- On the product radical and compact quotient measure, multiplying the covered orbital
integral by the relative Weyl factor gives the normalized radical constant term. -/
theorem coverOrbitalIntegral_eq_radicalConstantTerm [μU.IsHaarMeasure] [IsProbabilityMeasure μK]
    (γ : GeneralLinear r F) (d : B.Levi F) (δ : σ.Extension)
    (hδ : projection σ δ = B.leviEmbedding F d)
    (hC : ∀ c ∈ twistedCentralizer (MonoidHom.id (GeneralLinear r F)) γ,
      Commute (sectionMap σ c) δ)
    (hd : relativeParabolicDiscriminant B F d ≠ 0)
    (f : σ.Extension → ℂ) (hf : @Continuous _ _ D.topology _ f)
    (hK : ∀ k : D.base, ∀ x, f ((D.lift k)⁻¹ * x * D.lift k) = f x) :
    (NNReal.sqrt (residueAbsoluteNNReal F (relativeParabolicDiscriminant B F d)) : ℂ) *
        coverOrbitalIntegral σ γ δ (kpRadicalCompactQuotientMeasure σ B D μU μK γ) f =
      (NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus B d : ℝ≥0) : ℂ) *
        ∫ u, f (δ * kpBlockRadicalLift σ hn B u) ∂μU := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : SecondCountableTopology (B.unipotentSubgroup F) :=
    inferInstanceAs (SecondCountableTopology (B.unipotentSubgroup F : Set (GeneralLinear r F)))
  let _ : SecondCountableTopology D.base :=
    inferInstanceAs (SecondCountableTopology (D.base : Set (GeneralLinear r F)))
  let C := twistedCentralizer (MonoidHom.id (GeneralLinear r F)) γ
  let q (p : B.unipotentSubgroup F × D.base) := leftQuotientMap C (p.1.val * p.2.val)
  let R := twistedRadicalFibre (1 : F ≃ₐ[F] F) B d
  let fU (u : B.unipotentSubgroup F) := f (δ * kpBlockRadicalLift σ hn B u)
  let fC := coverOrbitFunction σ γ δ hC f
  have hq : Continuous q := (leftQuotient_isOpenQuotientMap C).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have hfC : Continuous fC := continuous_coverOrbitFunction σ D γ δ hC hf
  have hfU : Continuous fU := hf.comp (continuous_const.mul
    (continuous_kpBlockRadicalLift σ hn B D))
  have hR : Continuous R := continuous_twistedRadicalFibre (1 : F ≃ₐ[F] F) B d
  have hslice (u : B.unipotentSubgroup F) (k : D.base) :
      fC (q (u, k)) = fU (R u) := by
    let s := kpBlockRadicalLift σ hn B
    have hπ : projection σ (s u * D.lift k) = u.val * k.val := by
      rw [map_mul, projection_kpBlockRadicalLift, D.projects]
    change f ((sectionMap σ (u.val * k.val))⁻¹ * δ * sectionMap σ (u.val * k.val)) = _
    rw [← hπ, sectionMap_inv_mul_mul_eq_of_projection]
    have hgroup : (s u * D.lift k)⁻¹ * δ * (s u * D.lift k) =
        (D.lift k)⁻¹ * ((s u)⁻¹ * δ * s u) * D.lift k := by group
    rw [hgroup, hK, kpBlockRadicalLift_conjugation σ hn B d hδ]
  have hOI : coverOrbitalIntegral σ γ δ (kpRadicalCompactQuotientMeasure σ B D μU μK γ) f =
      ∫ u, fU u ∂(μU.map R) := by
    rw [coverOrbitalIntegral_eq_integral_coverOrbitFunction σ γ δ hC]
    change (∫ x, fC x ∂((μU.prod μK).map q)) = _
    rw [integral_map hq.measurable.aemeasurable hfC.stronglyMeasurable.aestronglyMeasurable]
    calc
      (∫ x : B.unipotentSubgroup F × D.base, fC (q x) ∂(μU.prod μK)) =
          ∫ x : B.unipotentSubgroup F × D.base, fU (R x.1) ∂(μU.prod μK) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => hslice x.1 x.2)
      _ = ∫ u, fU (R u) ∂μU := by
        rw [← integral_map (φ := Prod.fst) measurable_fst.aemeasurable
          (f := fun u => fU (R u)) (hfU.comp hR).stronglyMeasurable.aestronglyMeasurable,
          Measure.map_fst_prod, measure_univ, one_smul]
      _ = ∫ u, fU u ∂(μU.map R) :=
        (integral_map hR.measurable.aemeasurable hfU.stronglyMeasurable.aestronglyMeasurable).symm
  let a := NNReal.sqrt (residueAbsoluteNNReal F (relativeParabolicDiscriminant B F d))
  let b := NNReal.sqrt ((LocalFieldData.ofInstances F).leviModulus B d : ℝ≥0)
  have ha : a ≠ 0 :=
    fun h => (map_ne_zero (residueAbsoluteNNReal F)).2 hd (NNReal.sqrt_eq_zero.mp h)
  have hpush : μU.map R = (a⁻¹ * b) • μU := radicalConjugationPushforward F r B μU d hd
  rw [hOI, hpush, ← coe_nnreal_smul, integral_smul_measure, Complex.real_smul]
  change ((a : ℝ) : ℂ) * (((a⁻¹ * b : ℝ≥0) : ℝ) * (∫ u, fU u ∂μU)) =
    ((b : ℝ) : ℂ) * (∫ u, fU u ∂μU)
  rw [← mul_assoc, ← Complex.ofReal_mul, ← NNReal.coe_mul, mul_inv_cancel_left₀ ha]

end Integral

end Langlands.KazhdanPatterson
