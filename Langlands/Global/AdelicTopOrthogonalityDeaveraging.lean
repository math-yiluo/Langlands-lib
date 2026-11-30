import Langlands.Global.AdelicTopPairingTransport
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Removing the compact average from square-integrable orthogonality at the full parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
open RestrictionSplitCentre (canonicalSubgroup map_mem_canonicalSubgroup)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "A" => AdelicGroupPoints F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Qtop" => NormOneRationalQuotient F (fam.M fam.top)
local notation "Γ" => rationalNormOneSubgroup F G
local notation "dm" => normOneRationalQuotientHaarMeasure F (fam.M fam.top)
local notation "dg" => normOneRationalQuotientHaarMeasure F G

/-- A function on the adelic points that is left invariant under the rational points and
satisfies the square-integrable orthogonality condition for the full standard parabolic is
orthogonal on the norm-one automorphic quotient to every square-integrable automorphic form,
after every left translation by a point of the positive split centre. In the conclusion both
functions are evaluated at the chosen representative of the quotient point, and there is no
integration over the compact subgroup. -/
def TopOrthogonalityDeaveragingStatement : Prop :=
  ∀ (K : Subgroup A) (hK : IsIwasawaCompact (fam.p fam.top) K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (u : A → ℂ),
    IsLeftInvariantUnder F G (rationalSubgroup F G) u →
    fam.IsSquareIntegrableOrthogonal K hK.isCompact rho hsmooth hcalc fam.top u →
    ∀ ψ : A → ℂ,
      IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p fam.top)
        (fam.iU fam.top) (fam.l fam.top) ψ →
      ∀ z ∈ canonicalSubgroup F G,
        Integrable (fun q : Q => ψ (q.out : normOneSubgroup F G).val *
            starRingEnd ℂ (u (z * (q.out : normOneSubgroup F G).val))) dg ∧
          ∫ q : Q, ψ (q.out : normOneSubgroup F G).val *
            starRingEnd ℂ (u (z * (q.out : normOneSubgroup F G).val)) ∂dg = 0

set_option maxHeartbeats 2000000 in
theorem topOrthogonalityDeaveraging : fam.TopOrthogonalityDeaveragingStatement := by
  intro K hK N d rho hsmooth hcalc u hu horth ψ hψ z hz
  obtain ⟨hψrat, hψcent⟩ := fam.topInducingInvariance hK hψ
  let ek := compactHaarProbability F G K hK.isCompact
  let L := fam.l fam.top ≫ fam.p fam.top
  let : IsIso L := fam.isIso_topLevi
  let e := asIso L
  let qIso := normOneQuotientIso e
  obtain ⟨t, ht, hmeasure⟩ := normOneQuotientIsoHaar e
  let kOne (k : K) : normOneSubgroup F G :=
    ⟨k.val, compactSubgroup_le_normOneSubgroup F G K hK.isCompact k.property⟩
  have := normOneHaarRightInvariant F G fam.connectedReductive.smooth
    fam.connectedReductive.connectedSpace
  let eK (k : K) : Qtop ≃ᵐ Q :=
    qIso.trans (LeftCosetSpace.rightTranslateHomeomorph Γ (kOne k)).toMeasurableEquiv
  have hfibre (k : K) : Measure.map (eK k) dm = (t : ℝ≥0∞) • dg := by
    have hshift : MeasurePreserving (LeftCosetSpace.rightTranslate Γ (kOne k)) dg dg :=
      measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (kOne k)
    change Measure.map (LeftCosetSpace.rightTranslate Γ (kOne k) ∘ qIso) dm = _
    rw [← Measure.map_map hshift.measurable qIso.measurable, hmeasure,
      Measure.map_smul _ hshift.measurable.aemeasurable, hshift.map_eq]
  -- a point of the positive split component of the full parabolic above `z`
  let y := map F G (fam.M fam.top) e.inv z
  have hy : y ∈ canonicalSubgroup F (fam.M fam.top) := map_mem_canonicalSubgroup e.symm hz
  have hyz : map F (fam.M fam.top) G L y = z := by
    change map F (fam.M fam.top) G e.hom (map F G (fam.M fam.top) e.inv z) = _
    rw [← map_comp_apply_of_hom, e.inv_hom_id]
    change z ≫ 𝟙 G.X = z
    exact Category.comp_id _
  rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
    (fam.isCompatible fam.top).splitComponent] at hy
  obtain ⟨t₀, ht₀, hty⟩ := hy
  let x : AdelicGroupPoints F (fam.P fam.top) :=
    map F (fam.A fam.top).toGrp (fam.P fam.top) (fam.a fam.top ≫ fam.l fam.top) t₀
  have hx : x ∈ fam.positiveSplitComponent fam.top := ⟨t₀, ht₀, rfl⟩
  have hxz : map F (fam.P fam.top) G (fam.p fam.top) x = z := by
    rw [← hyz, ← hty]
    change map F (fam.P fam.top) G (fam.p fam.top)
      (map F (fam.A fam.top).toGrp (fam.P fam.top) (fam.a fam.top ≫ fam.l fam.top) t₀) =
      map F (fam.M fam.top) G L (map F (fam.A fam.top).toGrp (fam.M fam.top) (fam.a fam.top) t₀)
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, Category.assoc]
  have hzc : ∀ g : A, g * z = z * g :=
    Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F G hz)
  let Ft (q : Q) : ℂ := ψ (q.out : normOneSubgroup F G).val *
    starRingEnd ℂ (u (z * (q.out : normOneSubgroup F G).val))
  let I := fam.squareIntegrablePairingIntegrand K fam.top x ψ u
  have heq (k : K) (q : Qtop) : I (k, q) = Ft (eK k q) := by
    have hq : LeftCosetSpace.mk (rationalNormOneSubgroup F (fam.M fam.top)) q.out = q :=
      Quotient.out_eq q
    let n : normOneSubgroup F G := normOnePointsIso e q.out * kOne k
    have hpt : eK k q = LeftCosetSpace.mk Γ n := by
      change LeftCosetSpace.rightTranslate Γ (kOne k) (normOneQuotientIso e q) = _
      conv_lhs => rw [← hq]
      rw [normOneQuotientIso_mk, LeftCosetSpace.rightTranslate_mk]
    let w : A := map F (fam.M fam.top) G L
      (q.out : normOneSubgroup F (fam.M fam.top)).val * k.val
    have hw : n.val = w := rfl
    obtain ⟨g₀, hg₀, hout⟩ := LeftCosetSpace.exists_out_mk Γ n
    have hg₀rat : g₀.val ∈ rationalSubgroup F G :=
      (rationalNormOneSubgroupInclusion F G ⟨g₀, hg₀⟩).property
    have hval : ((eK k q).out : normOneSubgroup F G).val = g₀.val * w := by
      rw [hpt, hout]
      rfl
    change ψ (map F (fam.P fam.top) G (fam.p fam.top) x * map F (fam.M fam.top) G L
        (q.out : normOneSubgroup F (fam.M fam.top)).val * k.val) *
        starRingEnd ℂ (u (map F (fam.P fam.top) G (fam.p fam.top) x * map F (fam.M fam.top) G L
          (q.out : normOneSubgroup F (fam.M fam.top)).val * k.val)) =
      ψ ((eK k q).out : normOneSubgroup F G).val *
        starRingEnd ℂ (u (z * ((eK k q).out : normOneSubgroup F G).val))
    rw [hval, hxz, mul_assoc z, hψcent z hz w, hψrat g₀.val hg₀rat w, ← mul_assoc z g₀.val w,
      ← hzc g₀.val, mul_assoc g₀.val z w, hu g₀.val hg₀rat (z * w)]
  obtain ⟨hI, hI0⟩ := horth ψ hψ x hx
  change Integrable I (ek.prod dm) at hI
  change ∫ p, I p ∂(ek.prod dm) = 0 at hI0
  have hFt : Integrable Ft dg := by
    obtain ⟨k₀, hk₀⟩ := hI.prod_right_ae.exists
    have h1 : Integrable (Ft ∘ eK k₀) dm :=
      hk₀.congr (Filter.Eventually.of_forall fun q => heq k₀ q)
    have h2 : Integrable Ft (Measure.map (eK k₀) dm) := (integrable_map_equiv (eK k₀) Ft).mpr h1
    rw [hfibre] at h2
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr ht.ne') ENNReal.coe_ne_top).mp h2
  refine ⟨hFt, ?_⟩
  have hfib (k : K) : ∫ q, I (k, q) ∂dm = ((t : ℝ) : ℂ) * ∫ q, Ft q ∂dg := by
    simp_rw [heq k]
    rw [← integral_map_equiv (eK k) Ft, hfibre, integral_smul_measure, ENNReal.coe_toReal,
      Complex.real_smul]
  have htot : ∫ p, I p ∂(ek.prod dm) = ((t : ℝ) : ℂ) * ∫ q, Ft q ∂dg := by
    rw [integral_prod _ hI]
    simp_rw [hfib]
    rw [integral_const, probReal_univ, one_smul]
  rw [htot] at hI0
  have ht0 : ((t : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ht.ne'
  exact (mul_eq_zero.mp hI0).resolve_left ht0

end Langlands.Global.StandardParabolicFamily
